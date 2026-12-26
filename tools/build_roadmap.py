"""Run from the repository root. Only an audited declaration can turn a card green."""
from collections import Counter
from graphlib import TopologicalSorter
from html import escape as esc
from pathlib import Path
import json, re, sys
from graph import render

SITE = 'https://josiahpark.github.io/farey-lean-formalization/'
RUNS = 'https://github.com/JosiahPark/farey-lean-formalization/actions/workflows/verify.yml?query=branch%3Amain'
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}

def save(path, data):
    Path(path).write_text(data if isinstance(data,str) else json.dumps(data,indent=2,ensure_ascii=False)+'\n')

groups=json.loads(Path('docs/roadmap_config.json').read_text())
src={}
for path in sorted(Path('Farey').glob('*.lean')):
    for line,s in enumerate(path.read_text().splitlines(),1):
        m=re.match(r'^theorem\s+(\S+)',s)
        if m:
            name=m[1]
            if name in src: raise ValueError(name)
            src[name]=f'{path}#L{line}'
if len(sys.argv)>1:
    log=Path(sys.argv[1]).read_text()
    audit={}
    for name in src:
        m=re.search(re.escape("'Farey."+name+"'")+r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", log)
        if not m: raise ValueError('No audit for '+name)
        ax=sorted(x.strip() for x in (m[1] or '').split(',') if x.strip())
        audit[name]={'source':src[name],'axioms':ax}
else:
    audit=json.loads(Path('verification/STATUS.json').read_text())
if not audit: raise ValueError('Empty audit')
if {k:v['source'] for k,v in audit.items()}!=src: raise ValueError('Refresh audit')
for name,v in audit.items():
    if set(v['axioms'])-ALLOWED: raise ValueError('Unexpected axiom in '+name)

# Places in the paper. The arXiv HTML names its anchors S3.Thmtheorem1, S3.E6 and S1.SS3; the
# PDF names the same places theorem.3.1, equation.3.6 and subsection.1.3.
paper=json.loads(Path('tools/paper.json').read_text())
def paper_place(name):
    m=re.fullmatch(r'(Theorem|Lemma|Corollary|Equation|Section) (\d+)(?:\.(\d+))?',name)
    if not m or (m[1]!='Section' and not m[3]): raise ValueError('Unknown place in the paper: '+name)
    kind,sec,num=m.groups()
    anchor,dest={'Equation':(f'S{sec}.E{num}',f'equation.{sec}.{num}'),
                 'Section':(f'S{sec}.SS{num}',f'subsection.{sec}.{num}') if num else (f'S{sec}',f'section.{sec}'),
                 }.get(kind,(f'S{sec}.Thmtheorem{num}',f'theorem.{sec}.{num}'))
    return dict(name=name,pdf=f"{paper['pdf']}#nameddest={dest}",html=f"{paper['html']}#{anchor}")
def paper_text(ref):
    links=', '.join(f"[{x['name']}]({x['pdf']}) ([web]({x['html']}))" for x in ref['at'])
    if ref['note']=='cited': return 'Supports the bound cited, without proof, in the proof of '+links
    return links+(' · '+ref['note'] if ref['note'] else '')
paper_refs={k:dict(at=[paper_place(n) for n in v['at']],note=v['note']) for k,v in paper['items'].items()}

deps_by_id={g+str(i):row[2].split() for g,_,_,rows in groups for i,row in enumerate(rows,1)}
dependency_order=list(TopologicalSorter(deps_by_id).static_order())
cards={}
checklist=[]
for g,title,ref,rows in groups:
    checklist+=['',f'## {g} · {title} ({ref})','']
    for i,(label,statement,deps,module,*names) in enumerate(rows,1):
        key=g+str(i)
        path='Farey/'+module+'.lean'
        if any(d not in deps_by_id for d in deps.split()): raise ValueError(key)

        # Supporting lemmas are auditable even while the full item is blocked.
        support = []
        if names and isinstance(names[-1], dict):
            support = names.pop()['support']
            if names or not support or not isinstance(support, list):
                raise ValueError('Invalid supporting declarations for '+key)
        for n in names or support:
            if audit[n]['source'].split('#')[0]!=path: raise ValueError(n)
        cards[key]=dict(label=label,statement=statement,deps=deps.split(),path=path,names=names)
        if support:
            cards[key]['support']=support
        # A new item without an entry in tools/paper.json simply has no paper link.
        if key in paper_refs: cards[key]['paper']=paper_refs[key]
        links=', '.join('['+n+']('+audit[n]['source']+')' for n in names or support)
        if support:
            links='Supporting lemmas only · '+links
        checklist+=['- ['+('x' if names else ' ')+'] **'+key+' · '+label+'** — '+statement,
                    '  - Needs '+(deps or 'no earlier item')+' · '+(links or 'Target `'+path+'`')]
        if key in paper_refs: checklist.append('  - Paper: '+paper_text(paper_refs[key]))
if set(paper_refs)-set(cards): raise ValueError('Unknown item in tools/paper.json')
for k,a in cards.items():
    unblocked=all(cards[d]['names'] for d in a['deps'])
    if a['names'] and not unblocked: raise ValueError(k)
    a['state']='Formalized' if a['names'] else ('Ready' if unblocked else 'Waiting')
    # An unfinished item whose supporting lemmas are audited is shown in light green.
    a['partial']=bool(a.get('support'))

def item_links(keys, labels=False):
    return ', '.join(f"[{k} · {cards[k]['label']}]({SITE}#{k})" if labels else
                     f'[{k}]({SITE}#{k})' for k in keys) or '—'

def ready_prerequisites(items):
    """Include indirect prerequisites, once each and in checklist order."""
    needed=set(items)
    for key in reversed(dependency_order):
        if key in needed:
            needed.update(deps_by_id[key])
    return [k for k in cards if k in needed and cards[k]['state']=='Ready']

# Both the checklist and the interactive page use the same paper-result classifications.
results=json.loads(Path('tools/results.json').read_text())
if len({r[0] for r in results}) != len(results): raise ValueError('Duplicate result ID')
# A source label may require several distinct comparison targets.
targets=json.loads(Path('tools/palomar.json').read_text())
if list(targets) != [r[1] for r in results]:
    raise ValueError('Palomar labels differ from the ordered paper results')
seen_targets=set()
result_rows=[]
result_states=Counter()
for row in results:
    key,name,sub,target,items,main=row
    if key in cards or target not in items or not set(items)<=cards.keys() or len(items)!=len(set(items)):
        raise ValueError(key)
    selected=targets[name]
    available={n for item in items for n in cards[item]['names']}
    if not selected or len(set(selected))!=len(selected) or seen_targets.intersection(selected):
        raise ValueError('Empty or duplicate comparison target for '+name)
    if missing:=set(selected)-available:
        raise ValueError(f'{name} has targets outside its audited items: {sorted(missing)}')
    seen_targets.update(selected)
    decl_links=', '.join(f'[`{n}`]({audit[n]["source"]})' for n in selected)
    done=[i for i in items if cards[i]['state']=='Formalized']
    todo=[i for i in items if i not in done]
    state='Formalized' if not todo else ('Partial' if done else 'Open')
    result_states[state]+=1
    starts=ready_prerequisites(todo)
    place=paper_place(name)
    row.extend([state, starts, place])
    result_rows.append(f'| [{name}]({SITE}#{key}) · {sub} · [PDF]({place["pdf"]}), [web]({place["html"]}) | {state} | {decl_links} | {item_links(done)} | {item_links(todo)} | {item_links(starts)} |')

total=len(cards)
count=sum(a['state']=='Formalized' for a in cards.values())
ready=[k for k,a in cards.items() if a['state']=='Ready']
partial=[k for k,a in cards.items() if a['partial']]
ready_shown=[k for k in ready if not cards[k]['partial']]
waiting=total-count-len(partial)-len(ready_shown)
headline=f'{count} of {total} work items formalized'
items_summary=(f'**{headline}**' + (f' · {len(partial)} partly proved' if partial else '')
               + f' · {len(ready_shown)} ready · {waiting} waiting')
results_summary=(f"**{result_states['Formalized']} of {len(results)} paper results formalized**"
                 f" · {result_states['Partial']} partial · {result_states['Open']} open")
modules=Counter(v['source'].split('#')[0] for v in audit.values())
audit_summary=f'**{len(audit)} theorems audited** across {len(modules)} modules'
status=[
    '# Lean formalization report', '',
    f'{audit_summary} · [Audit data](STATUS.json) · [CI runs on main]({RUNS})', '',
    f'{items_summary} · [Checklist](../ROADMAP.md)', '',
    f'{results_summary} · [Remaining steps](../ROADMAP.md#paper-results)', '',
    'The audit checks each public theorem with `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. '
    'Private helpers have no separate row. All hypotheses in the linked statements still apply.', '',
    'A paper result requires every work item listed for it. Several theorems can support one item.', '',
    '| Module | Audited theorems |', '| --- | ---: |',
    *[f'| [{Path(path).name}](../{path}) | {n} |' for path,n in modules.items()],
    '', '## Axiom dependencies', '', '| Declaration | Kernel dependencies |','|---|---|']
for name,v in audit.items():
    status.append(f"| [Farey.{name}](../{v['source']}) | {', '.join(v['axioms']) or 'None'} |")
if len(sys.argv)>1: save('verification/STATUS.json',audit)
save('verification/STATUS.md','\n'.join(status)+'\n')

md=[
    '# Farey sequences · Lean formalization roadmap', '',
    f'[Map](docs/roadmap.svg) · [Interactive dependency graph]({SITE}?view=graph) · [Full SVG](docs/dependencies.svg) · '
    '[Paper · arXiv:2612.25953v1](https://arxiv.org/abs/2612.25953v1)', '',
    'The Farey sequence of order n lists the reduced fractions in [0, 1] with denominator at most n. '
    'The discrepancy uses the positive nodes, including 1 and omitting 0.', '',
    'Each item links to its place in the paper: the numbered statement (its proof follows it) or the statement whose proof uses it. '
    'The first link points to that place in the PDF by name; a viewer that does not follow named places opens the first page. '
    'The web link opens the same place in the HTML version.', '',
    f'Follow [the ordered nodes]({SITE}#A5) to [the quadratic identity]({SITE}#L21), then explore '
    f'[Gaussian reconstruction]({SITE}#T31), [sparse sampling]({SITE}#T43) or '
    f'[the weak Mertens equivalence]({SITE}#T71).', '',
    f'{audit_summary} · [Axiom report](verification/STATUS.md)', '', items_summary, '',
    f'{results_summary} · [Paper results](#paper-results)', '']
if ready:
    md.append(f'**Next in checklist order** · {item_links(ready[:1], labels=True)}')
    if len(ready)>1: md+=['',f'**Also ready** · {item_links(ready[1:], labels=True)}']
md+=checklist+[
    '', '## Paper results', '',
    'Formalized means all listed items have audited proofs in the stated formulation. Partial means only some do. '
    'Open means none of the listed items has a proof yet. The last column traces unfinished items back to all ready prerequisites, including indirect ones.', '',
    'The comparison column links the development declarations for the [Palomar package](https://github.com/JosiahPark/farey-palomar). '
    'The package requires its own build and mechanical verification. See [scope and hypotheses](PALOMAR.md).', '',
    '| Paper result | Status | Comparison declarations | Formalized items | Remaining items | Ready to start |', '| --- | --- | --- | --- | --- | --- |',
    *result_rows, '', '## Updating the roadmap', '',
    'Choose a ready item and read its hypotheses in the paper. Add its proof to the indicated module, import it in `Farey.lean` '
    'and list its theorem names in [the roadmap data](docs/roadmap_config.json) once the item is complete. '
    'For an incomplete item, use a final object such as `{"support": ["lemma_name"]}` in place of theorem names. '
    'These links do not count toward completion. CI audits the declarations and regenerates the reports using the [paper result mappings](tools/results.json) '
    'and the [paper links](tools/paper.json).']
save('ROADMAP.md','\n'.join(md)+'\n')

# The counts on the front page. Only the text between the markers is replaced.
def listing(items, last=' and '):
    return items[0] if len(items)==1 else ', '.join(items[:-1])+last+items[-1]
done_links=[f'[{r[1]}]({SITE}#{r[0]})' for r in results if r[6]=='Formalized']
front='\n\n'.join([
    f"**{len(done_links)} of {len(results)} paper results formalized with their stated hypotheses** · {len(audit)} theorems · {count} of {total} work items",
    *(['Covered here are '+listing(done_links)+'.'] if done_links else []),
    f"The [comparison map](PALOMAR.md) distinguishes external inputs from proved conclusions. Partly formalized: {result_states['Partial']}. "
    f"Open: {result_states['Open']}. See the [full table](ROADMAP.md#paper-results)."])
audit_line=(f'The [Lean audit](verification/STATUS.md) covers **{len(audit)} theorems** across {len(modules)} modules '
            f'using only `propext`, `Classical.choice` and `Quot.sound`. The [roadmap](ROADMAP.md) records **{headline}**.')
readme=Path('README.md').read_text()
for tag,text in [('results',front),('audit',audit_line)]:
    start,end=f'<!-- {tag}:start (written by tools/build_roadmap.py) -->',f'<!-- {tag}:end -->'
    if readme.count(start)!=1 or readme.count(end)!=1 or readme.index(start)>readme.index(end):
        raise ValueError(f'README.md needs one pair of {tag} markers')
    readme=readme[:readme.index(start)+len(start)]+'\n'+text+'\n'+readme[readme.index(end):]
save('README.md',readme)

height=106+sum(58+68*((len(r)+3)//4) for _,_,_,r in groups)
coverage=f"{len(audit)} audited theorems · {result_states['Formalized']} of {len(results)} paper results formalized"
svg=[f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 {height}" width="960" height="{height}" font-family="-apple-system, Segoe UI, Helvetica, Arial, sans-serif" role="img" aria-label="Farey sequences formalization. {headline}. {coverage}. {len(partial)} partly proved, {len(ready_shown)} ready, {waiting} waiting.">']
def rect(x,y,w,h,color,r=8):
    svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{color}"/>')
def txt(x,y,s,size=15,c='#1d2935',weight=500):
    font='font-family="ui-monospace, Menlo, Consolas, monospace"' if size in (12,14) else ''
    svg.append(f'<text {font} x="{x}" y="{y}" fill="{c}" font-size="{size}" font-weight="{weight}">{esc(s)}</text>')
rect(0,0,960,height,'#f6f7f4')
txt(24,35,'Farey sequences · Lean formalization',20,weight=600)
txt(24,64,headline,16,'#156044',600)
txt(460,35,coverage,16,weight=600)
txt(460,64,f'{count} FORMALIZED',13,'#156044',700)
txt(592,64,f'{len(partial)} PARTIAL',13,'#2f7d55',700)
txt(695,64,f'{len(ready_shown)} READY',13,'#91580e',700)
txt(788,64,f'{waiting} WAITING',13,'#586473',700)
rect(24,79,912,6,'#dfe3de')
rect(24,79,912*(count+len(partial))/total,6,'#9fd3b6')
rect(24,79,912*count/total,6,'#248363')
y=99
for g,title,ref,rows in groups:
    rect(14,y,932,40+68*((len(rows)+3)//4),'#e9ebe5')
    txt(28,y+26,g+'    '+title,17,weight=600)
    txt(855,y+26,ref,15)
    for i in range(len(rows)):
        k=g+str(i+1)
        a=cards[k]
        state='Partial' if a['partial'] else a['state']
        bg,fg={'Formalized':('#d0ecde','#10583d'),'Partial':('#d0ecde','#10583d'),'Ready':('#ffedce','#834909'),'Waiting':('#ffffff','#465566')}[state]
        x=26+229*(i%4)
        yy=y+38+68*(i//4)
        svg.append(f'<g id="{k}"><title>{esc(a["statement"])}</title>')
        rect(x,yy,219,58,bg)
        if state=='Partial':
            svg.append(f'<rect x="{x+1}" y="{yy+1}" width="217" height="56" rx="7" fill="none" stroke="#2f8a5e" stroke-width="2" stroke-dasharray="6 4"/>')
        txt(x+11,yy+21,k+'   '+state.upper(),12,fg,600)
        txt(x+11,yy+44,a['label'],14,fg,500)
        svg.append('</g>')
    y+=58+68*((len(rows)+3)//4)
svg.append('</svg>')
image=''.join(svg)
save('docs/roadmap.svg',image)
graph=render(cards)
save('docs/dependencies.svg',graph)
page=Path('tools/template.html').read_text().replace('@@GRAPH@@',graph).replace('@@GROUPS@@',json.dumps([g[:3] for g in groups],ensure_ascii=False)).replace('@@DATA@@',json.dumps(cards,ensure_ascii=False)).replace('@@AUDIT@@',json.dumps(audit))
save('docs/explorer.html',page)
template=Path('tools/stealth.html').read_text()
for name,value in [('DATA',cards),('AUDIT',audit),('GROUPS',[g[:3] for g in groups]),('RESULTS',results)]:
    template=template.replace('@@'+name+'@@',json.dumps(value,ensure_ascii=False).replace('<',r'\u003c'))
save('docs/index.html',template)
print(headline)
