"""Render Proof.md with Pandoc 3.1.11.1 and typst 0.15.2 (Python binding)."""
from pathlib import Path
import subprocess
import sys
import typst

source = Path(__file__).with_name("Proof.md")
body = subprocess.check_output(["pandoc", "-f", "markdown", "-t", "typst",
                                "--wrap=none", str(source)], text=True)
for i in (2,3,4):
    body = body.replace(f"== {i}.",f"#pagebreak()\n== {i}.")
body = body.replace(r"#scale(x: 120%, y: 120%)[\(]", "(")
body = body.replace(r"#scale(x: 120%, y: 120%)[\)]", ")")
styles = r"""
#set document(title:"Coordination shells in the 6H diamond-type net")
#let ink=rgb("#172d43")
#let teal=rgb("#006b65")
#set page(paper:"a4",margin:(x:58pt,top:64pt,bottom:60pt),
 header: context [
   #set text(font:"DejaVu Sans",size:8pt,weight:"bold",fill:teal)
   A403066   /   RESEARCH NOTE #h(1fr) DISCRETE GEOMETRY
   #v(3pt)
   #line(length:100%,stroke:0.7pt+teal)
 ],
 footer: context [
   #line(length:100%,stroke:0.45pt+rgb("#b8cbc9"))
   #set text(font:"DejaVu Sans",size:8pt,fill:ink)
   AI-assisted draft  /  Lean 4.19.0   #h(1fr) #counter(page).display("1")  /  4
 ])
#set text(font:"Libertinus Serif",size:13.7pt,fill:ink,lang:"en")
#set par(leading:0.60em,justify:true,spacing:0.88em)
#show heading.where(level:1): set text(font:"DejaVu Sans",size:17.4pt,fill:ink)
#show heading.where(level:2): set text(font:"DejaVu Sans",size:15pt,fill:teal)
#show link: set text(fill:teal)
#show math.equation.where(block:true): set block(above:10pt,below:10pt)
"""
typst.compile((styles+body).encode(),output=sys.argv[1] if len(sys.argv)>1 else 'Proof.pdf')
