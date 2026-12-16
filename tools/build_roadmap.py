"""Run from the repository root. Only an audited declaration can turn a card green."""
from pathlib import Path
from html import escape as esc
import json, re, sys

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
        if set(ax)-{'propext','Quot.sound','Classical.choice'}: raise ValueError(name)
        audit[name]={'source':src[name],'axioms':ax}
    if not audit: raise ValueError('Empty audit')
    save('verification/STATUS.json',audit)
else:
    audit=json.loads(Path('verification/STATUS.json').read_text())
if {k:v['source'] for k,v in audit.items()}!=src: raise ValueError('Refresh audit')
status=['# Lean verification report','','Each row is a named theorem from the imported Farey modules checked by the axiom audit. Hypotheses remain in the linked statements.','','| Declaration | Kernel dependencies |','|---|---|']
for name,v in audit.items():
    status.append(f"| [Farey.{name}](../{v['source']}) | {', '.join(v['axioms']) or 'None'} |")
save('verification/STATUS.md','\n'.join(status)+'\n')
from graph import render
from graphlib import TopologicalSorter
deps_by_id={g+str(i):row[2].split() for g,_,_,rows in groups for i,row in enumerate(rows,1)}
list(TopologicalSorter(deps_by_id).static_order())
cards={}
md=['# Farey verification roadmap','','[Map](docs/roadmap.svg) · [Axiom report](verification/STATUS.md) · [Paper](https://github.com/JosiahPark/Farey-Sequences-and-RH/blob/main/Farey_Discrepancy_Mean_Sq.pdf)','','Take the first unchecked item whose prerequisites are verified. Read the corresponding statement and hypotheses in the paper. Add its proof to the indicated module, import it in Farey.lean and append its theorem name to the item in docs/roadmap_config.json. CI checks these names and regenerates the reports. A checked sublemma covers only its own statement.']
for g,title,ref,rows in groups:
    md+=['',f'## {g} · {title} ({ref})','']
    for i,(label,statement,deps,module,*names) in enumerate(rows,1):
        key=g+str(i)
        path='Farey/'+module+'.lean'
        if any(d not in deps_by_id for d in deps.split()): raise ValueError(key)

        for n in names:
            if audit[n]['source'].split('#')[0]!=path: raise ValueError(n)
        cards[key]=dict(label=label,statement=statement,deps=deps.split(),path=path,names=names)
        links=', '.join('['+n+']('+audit[n]['source']+')' for n in names)
        md+=['- ['+('x' if names else ' ')+'] **'+key+' · '+label+'** — '+statement,
             '  - Needs '+(deps or 'no earlier item')+' · '+(links or 'Target `'+path+'`')]
for k,a in cards.items():
    if a['names'] and not all(cards[d]['names'] for d in a['deps']): raise ValueError(k)
md.insert(4,'[Interactive dependency graph](https://josiahpark.github.io/farey-lean-formalization/?view=graph) · [Full SVG](docs/dependencies.svg)\n')
save('ROADMAP.md','\n'.join(md)+'\n')
total=len(cards)
count=sum(bool(v['names']) for v in cards.values())
headline=f'{count} of {total} work items verified'
height=106+sum(58+68*((len(r)+3)//4) for _,_,_,r in groups)
svg=[f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 {height}" width="960" height="{height}" font-family="-apple-system, Segoe UI, Helvetica, Arial, sans-serif" role="img" aria-label="Farey roadmap. {headline}">']
def rect(x,y,w,h,color,r=8):
    svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{color}"/>')
def txt(x,y,s,size=15,c='#1d2935',weight=500):
    font='font-family="ui-monospace, Menlo, Consolas, monospace"' if size in (12,14) else ''
    svg.append(f'<text {font} x="{x}" y="{y}" fill="{c}" font-size="{size}" font-weight="{weight}">{esc(s)}</text>')
rect(0,0,960,height,'#f6f7f4')
txt(24,35,'Farey discrepancy',24,weight=600)
txt(24,64,headline,16,'#156044',600)
txt(545,36,'VERIFIED',13,'#156044',700)
txt(664,36,'READY',13,'#91580e',700)
txt(764,36,'NEEDS EARLIER ITEMS',13,'#586473',700)
rect(24,79,912,6,'#dfe3de')
rect(24,79,912*count/total,6,'#248363')
y=99
for g,title,ref,rows in groups:
    rect(14,y,932,40+68*((len(rows)+3)//4),'#e9ebe5')
    txt(28,y+26,g+'    '+title,17,weight=600)
    txt(855,y+26,ref,15)
    for i in range(len(rows)):
        k=g+str(i+1)
        a=cards[k]
        state='Verified' if a['names'] else ('Ready' if all(cards[d]['names'] for d in a['deps']) else 'Waiting')
        a['state']=state
        bg,fg={'Verified':('#d0ecde','#10583d'),'Ready':('#ffedce','#834909'),'Waiting':('#ffffff','#465566')}[state]
        x=26+229*(i%4)
        yy=y+38+68*(i//4)
        svg.append(f'<g id="{k}"><title>{esc(a["statement"])}</title>')
        rect(x,yy,219,58,bg)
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
results=json.loads(Path('tools/results.json').read_text())
if len({r[0] for r in results}) != len(results): raise ValueError('Duplicate result ID')
for key,name,sub,target,items,main in results:
    if key in cards or target not in items or not set(items)<=cards.keys():
        raise ValueError(key)
template=Path('tools/stealth.html').read_text()
for name,value in [('DATA',cards),('AUDIT',audit),('GROUPS',[g[:3] for g in groups]),('RESULTS',results)]:
    template=template.replace('@@'+name+'@@',json.dumps(value,ensure_ascii=False).replace('<',r'\u003c'))
save('docs/index.html',template)
print(headline)
