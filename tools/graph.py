"""Route paper dependencies with Graphviz and render accessible SVG links."""
import subprocess
from html import escape

def render(cards):
    dot=['digraph {','graph [nodesep=.23, ranksep=.52, margin=0, splines=spline];',
         'node [shape=box, fixedsize=true, width=2.22, height=.70, label=""];',
         'edge [arrowsize=.7];']
    for k,a in cards.items():
        dot.append(k+';')
        dot.extend(f'{d} -> {k};' for d in a['deps'])
    dot.extend(['{rank=same; B4; F2; D1; D2;}', '{rank=same; C2; D3; B5; E2;}', '{rank=same; B2; E5;}'])
    dot.append('}')
    plain=subprocess.run(['dot','-Tplain'],input='\n'.join(dot),capture_output=True,text=True,check=True).stdout
    parts=[line.split() for line in plain.splitlines()]
    w,h=[float(x)*72 for x in parts[0][2:4]]
    svg=[f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="-10 -10 {w+20:.1f} {h+20:.1f}" width="{w+20:.0f}" role="group" aria-label="Paper dependencies from prerequisites to results" font-family="Arial,sans-serif">',
        '<defs><marker id="tip" markerWidth="7" markerHeight="7" refX="5.5" refY="3" orient="auto"><path d="M0 0L6 3L0 6Z" fill="#64748b"/></marker></defs>']
    def xy(x,y):
        return float(x)*72,h-float(y)*72
    for r in parts:
        if r[0]!='edge':continue
        _,u,v,n,*pts=r
        points=[xy(*pts[i:i+2]) for i in range(0,int(n)*2,2)]
        path='M'+' C'.join([f'{points[0][0]:.1f},{points[0][1]:.1f}',' '.join(f'{x:.1f},{y:.1f}' for x,y in points[1:])])
        svg.append(f'<path data-from="{u}" data-to="{v}" d="{path}" fill="none" stroke="#8591a1" stroke-width="1.6" marker-end="url(#tip)"><title>{u} → {v}</title></path>')
    for r in parts:
        if r[0]!='node':continue
        k=r[1]
        a=cards[k]
        x,y=xy(*r[2:4])
        state='Partial' if a.get('partial') else a['state']
        bg,fg={'Formalized':('#d7eedf','#16583c'),'Partial':('#d7eedf','#16583c'),'Ready':('#ffedce','#794807'),'Waiting':('#ffffff','#475569')}[state]
        stroke=' stroke="#2f8a5e" stroke-width="2" stroke-dasharray="5 3"' if state=='Partial' else ' stroke="#acb7bd"'
        label=escape(a['label'])
        svg.append(f'<a data-key="{k}" href="https://josiahpark.github.io/farey-lean-formalization/#{k}" transform="translate({x:.1f} {y:.1f})" aria-label="{k} {label}, {state}"><title>{k} · {escape(a["statement"])}</title><rect x="-80" y="-25" width="160" height="50" rx="7" fill="{bg}"{stroke}/><text x="-70" y="-6" font-family="ui-monospace,Menlo,monospace" font-size="11" fill="{fg}">{k} · {state.upper()}</text><text x="-70" y="13" font-size="13" font-weight="600" fill="#1d2430">{label}</text></a>')
    return '\n'.join(svg+['</svg>'])
