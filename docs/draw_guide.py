"""Create a phone-friendly, illustrated reading guide. Requires ReportLab 4,
DejaVu Sans and Lato. Set GUIDE_FONTS to a directory of TTFs if needed."""
from pathlib import Path
import os
import sys
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as color, white
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle

fonts = Path(os.environ.get('GUIDE_FONTS', '/usr/share/fonts'))
def install(name, *filenames):
    for filename in filenames:
        path = next(fonts.rglob(filename), None)
        if path:
            pdfmetrics.registerFont(TTFont(name,str(path)))
            return
    raise RuntimeError(f'Need {filenames} in {fonts}')
install('Body','Lato_400Regular.ttf','Lato-Regular.ttf')
install('Bold','Lato_700Bold.ttf','Lato-Bold.ttf')
install('Math','DejaVuSans.ttf')
pdfmetrics.registerFontFamily('Body',normal='Body',bold='Bold')
W,H,M = 432,612,29
width = W-2*M
c=Canvas(sys.argv[1] if len(sys.argv)>1 else 'Guide.pdf', pagesize=(W,H),invariant=1)
c.setTitle('How many atoms are seven bonds away? | A403066')
c.setAuthor('AI-assisted research draft')
ink=color('#142d42')
teal=color('#006d65')
muted=color('#435e71')
ochre=color('#b14d1d')
soft=color('#eff6f5')
grey=color('#b3c6d0')
sand=color('#fff2df')

def txt(x,y,s,size=11,font='Body',col=ink,align='l'):
    c.setFont(font,size); c.setFillColor(col)
    {'l':c.drawString,'c':c.drawCentredString,'r':c.drawRightString}[align](x,H-y,s)
def line(x,y,X,Y,col=grey,t=1):
    c.setStrokeColor(col);c.setLineWidth(t);c.line(x,H-y,X,H-Y)
def rect(x,y,w,h,col=soft,rad=7):
    c.setFillColor(col);c.roundRect(x,H-y-h,w,h,rad,fill=1,stroke=0)
def dot(x,y,r,col=teal):
    c.setFillColor(col);c.circle(x,H-y,r,stroke=0,fill=1)
def page(n,label,title):
    global y
    txt(M,28,'A403066     /     '+label,9,'Bold',teal)
    txt(W-M,28,f'{n:02}    /    09',9,'Bold',muted,'r')
    line(M,39,W-M,39,teal,1.1)
    size=min(23, width/pdfmetrics.stringWidth(title,'Bold',1))
    txt(M,72,title,size,'Bold')
    y=87
def end():
    if y>570: print('CHECK page',c.getPageNumber(), y)
    line(M,576,W-M,576)
    txt(M,595,'6H DIAMOND-TYPE NET     /     READING GUIDE',8,'Bold',muted)
    txt(W-M,595,'AI-assisted draft',9,'Body',muted,'r')
    c.showPage()
def para(s,sz=12.35,after=8):
    global y
    p=Paragraph(s,ParagraphStyle('body',fontName='Body',fontSize=sz,leading=sz*1.33,
                textColor=ink,splitLongWords=False))
    _,h=p.wrap(width,900)
    p.drawOn(c,M,H-y-h);y+=h+after
def sub(s):
    global y
    txt(M,y+13,s,13.3,'Bold',teal);y+=21
def band(s,note=None,fill=soft):
    global y
    h=57 if note else 39
    rect(M,y,width,h,fill)
    size=min(15,(width-20)/pdfmetrics.stringWidth(s,'Math',1))
    txt(W/2,y+24,s,size,'Math',ink,'c')
    if note: txt(W/2,y+44,note,10.7,'Body',muted,'c')
    y+=h+11
def note(s):
    global y
    p=Paragraph(s,ParagraphStyle('point',fontName='Body',fontSize=11.8,
            leading=15.5,textColor=ink))
    _,h=p.wrap(width-24,900)
    rect(M,y,width,h+18,sand)
    p.drawOn(c,M+12,H-y-h-9);y+=h+24
def dots(a,b,cx,cy,scale,mark):
    pts=[(x,y) for x in range(-b,a+1) for y in range(-b,a+1) if -b<=x+y<=a]
    mid=(a-b)/3
    for x,j in pts:
        X=cx+scale*((x-mid)+(j-mid)/2)
        Y=cy-scale*.8660254*(j-mid)
        old=all(1-b<=v<=a-1 for v in (x,j,x+j))
        dot(X,Y,scale*.31,grey if mark and old else teal)
    return len(pts)

page(1,'THE QUESTION','How many atoms are seven bonds away?')
para('Imagine standing on one atom in an endless crystal. Each bond is one step. You can head in four directions. Which atoms do you reach <b>for the first time</b> on step seven?')
rect(M,y,width,118,soft)
cx=114
for dx,dy in [(0,-35),(-39,12),(0,36),(39,12)]:
    line(cx,y+56,cx+dx,y+56+dy,muted,1.7)
    dot(cx+dx,y+56+dy,7)
dot(cx,y+56,8,ochre)
txt(189,y+25,'THE FIRST THREE SHELLS',9,'Bold',teal)
for j,(name,value) in enumerate([('Start','1'),('One bond','4'),('Two bonds','12')]):
    txt(189,y+50+23*j,name,12,'Body')
    txt(369,y+50+23*j,value,15,'Bold',ink,'r')
txt(cx,y+110,'One atom and its four neighbors',8.6,'Body',muted,'c')
y+=131
sub('One atom gets one vote')
para('The set of atoms first reached after exactly n steps is called <b>shell n</b>. The number of atoms in it is written <b>a(n)</b>. Walk out and back and you are home. You took two steps, but home still belongs to shell zero.')
band('a(7) = 127','We will build this number one plane at a time.')
para('James Baker recorded an apparent pattern in OEIS A403066. We wanted to know whether it lasts forever. A proof lets us answer that question without visiting every atom.')
note('<b>What you can do with the result.</b> Ask for any shell, even a million bonds out, and get an exact answer with a short calculation. The crystal here is an ideal mathematical model.')
end()

page(2,'THE STACK','Why do six letters matter?')
para('The crystal repeats a stack of six <b>pairs of planes</b>. Each pair is a bilayer. A, B and C tell you how a bilayer sits sideways relative to its neighbors.')
rect(M,y,width,110,soft)
for i,letter in enumerate('ABCACBA'):
    x0=M+27+i*53
    txt(x0,y+20,letter,13,'Bold',teal if letter=='A' else ink,'c')
    for u in (0,1): rect(x0-15,y+29+u*9,30,5,teal if letter=='A' else muted,2)
    txt(x0,y+66,str((0,1,2,3,2,1,0)[i]),12,'Bold',ink,'c')
    if i<6: txt(x0+26.5,y+65,'+1' if i<3 else '−1',8,'Math',ochre,'c')
txt(W/2,y+94,'One repeat uses six bilayers. The last A starts the next repeat.',10,'Body',muted,'c')
y+=124
sub('A number that goes up and down')
para('Label the letters with the numbers in the diagram. The second A gets 3 so every shift between pairs is just +1 or −1. Dividing 3 by 3 leaves the same remainder as 0, so both labels still represent A. We call this repeating number <b>w</b>.')
sub('What is a hexagonal starting site?')
para('Look immediately above and below a bilayer. The first A has B on both sides, and the second A has C on both sides. That match is what “hexagonal” means here. The other bilayers fail this test.')
para('Number the bilayers starting with zero at the first A. If the bilayer number is k, its planes are 2k and 2k + 1. We start on plane 0. Moving to the other A reverses the signs of the sideways shifts. Flipping the stack swaps upper and lower sites. These changes preserve the bonds, so the same count works at every hexagonal site.')
end()

page(3,'ONE SLICE','How to keep track of a walk')
para('Number the planes by height h, starting at 0. Each step goes up or down by one. Seven steps can end at these heights.')
band('−7   −5   −3   −1     1     3     5     7')
sub('Some steps cannot take you sideways')
para('The first step up is vertical. The first step down is slanted. On the direct trip to h the two types alternate. Count the vertical bonds on that trip. Call the count <b>D</b>. Every route must cross each of those gaps.')
para('Take D away from n. What remains, <b>r</b>, is the most slanted steps the trip can use. Any spare pair of steps can be spent crossing a slanted bond and coming back.')
sub('Split that allowance into plus and minus')
para('A plus step raises w by 1. A minus step lowers it by 1. We start at 0 and end at the label <b>S</b>. If we use all r slanted steps, the plus count A and minus count B must obey both equations.')
band('A + B = r            A − B = S','So A = (r + S) / 2 and B = (r − S) / 2.')
note('<b>Try the lowest plane, h = −7.</b> Going down gives four slanted and three vertical steps. The bilayer is −4, with label 2. Thus A + B = 4 and A − B = 2, giving A = 3 and B = 1.')
end()

page(4,'THE MAP','How do we know no atoms are missing?')
para('Give each atom an address <b>(x, y)</b> on its plane. Every path to the same atom ends at the same address.')
sub('What a single step does')
para('One slanted choice keeps the address. The other two change x or y by 1, increasing on a plus step and decreasing on a minus step. A vertical step keeps the address. The hand proof shows how to line up these grids.')
band('−B ≤ x ≤ A      −B ≤ y ≤ A      −B ≤ x + y ≤ A','A and B count steps here. They are separate from the layer letters.')
para('A plus step adds at most 1 to each of x, y and their sum. With A plus steps the upper limit is A. With B minus steps the lower limit is −B.')
sub('Can we reach every address that passes?')
para('Start at (0, 0). Allow one extra plus step. Old addresses can stay. If x hits the new limit, subtract 1 from x to find its old address. Likewise for y. If only the sum hits the limit, both numbers are positive, so either subtraction works.')
para('For a minus step reverse the signs. A vertical step copies the picture. Choose the last step from the next plane toward home. When returning to height 0, use the plane below it.')
note('<b>Check one dot.</b> With A = 3 and B = 1, the address (2, 1) works. The address (2, 2) fails because its sum is 4. Checking x and y separately would overcount.')
end()

page(5,'FIRST ARRIVALS','Which atoms are really new?')
para('Height −1 is the upper plane of bilayer −1. Its label is 1 and D = 0. At step seven, A = 4 and B = 3. Two steps earlier, A = 3 and B = 2.')
rect(M,y,width,135,soft)
assert dots(3,2,119,y+53,13,False)==27
assert dots(4,3,305,y+53,13,True)==48
txt(119,y+116,'Step 5   /   27 reached',11,'Bold',ink,'c')
txt(305,y+116,'Step 7   /   27 old + 21 new',11,'Bold',ink,'c')
line(210,y+17,210,y+117,grey,.65)
y+=146
para('Count the rows on the right. Their lengths are 5, 6, 7, 8, 7, 6, 5 and 4. They add up to 48.')
sub('Why subtract step five?')
para('This plane can be visited only at odd times. A visitor at step one or three can spend the extra steps going out and back. Step five therefore includes every earlier arrival.')
band('48 − 27 = 21','Only the dark outer rim on the right belongs to shell seven.')
para('Rows lose one dot per step away from the widest row. Their total T is below. Reduce A and B by 1 and subtract that older total. The new rim on an interior plane has <b>3r</b> dots.',11.9,7)
band('T = (r + 1)² − [A(A + 1) + B(B + 1)] / 2')
end()

page(6,'A COMPLETE EXAMPLE','Add the eight planes')
para('The two ends can only be reached at step seven or later. Count all reachable points there. Elsewhere, count just the new rim.')
rect(M,y,width,209,soft)
for xx,word in [(69,'HEIGHT'),(118,'r'),(157,'NEW ATOMS'),(378,'TOTAL')]:
    txt(xx,y+19,word,9,'Bold',muted,'l' if xx==157 else 'r')
counts=[18,15,18,21,18,15,12,10]
for j,count in enumerate(counts):
    h=-7+2*j
    r=7-abs((h+1)//2)
    col=ochre if j in [0,7] else teal
    yy=y+38+21.8*j
    txt(69,yy,str(h).replace('-','−'),11.5,'Math',ink,'r')
    txt(118,yy,str(r),11.5,'Math',ink,'r')
    rect(157,yy-9.5,count*8.35,10,col,2)
    txt(378,yy,str(count),12,'Bold',col,'r')
    if j not in [0,7]: assert count==3*r
y+=222
sub('Check the two ends by hand')
para('Below, A = 3 and B = 1 give 4 + 5 + 4 + 3 + 2 = 18. Above, A = 3 and B = 0 give 4 + 3 + 2 + 1 = 10.')
para('Multiply r by 3 for each green bar. Each atom has only one height, so the bars count distinct atoms.')
band('18 + 15 + 18 + 21 + 18 + 15 + 12 + 10 = 127')
note('<b>Try it yourself.</b> At distance one, count three slanted choices below and one vertical choice above. How many neighbors is that?')
end()

page(7,'ANY DISTANCE','Turn the picture into a shortcut')
para('For any positive distance n, split n as evenly as possible. Call the smaller half <b>L</b> and the larger half <b>R</b>. At seven, L = 3 and R = 4. For an even number the halves are equal.')
sub('Add the two ends')
para('Use the row count from page 5. Since A + B is r and A − B is the label, we can rewrite four times the count at either end as follows. Use t = R for the bottom and t = L for the top. The label w reads the same in both directions.')
band('4 × end count = 3t² + 6t + 4 − w(t)²')
sub('Add the middle planes')
para('There are n − 1 of them. Start with n slanted steps on each. Deduct the vertical steps. On one side, the deductions run from 1 to L − 1. On the other they run from 1 to R − 1. A plane with zero deduction costs nothing. Multiply what remains by 3 to count the new rims.')
para('Use the shortcut 1 + 2 + … + m = m(m + 1)/2 for each side. Combining both ends and the middle gives this rule. The hand proof shows the algebra.')
band('8a(n) = 21n² + 16 − 3(R − L)² − 2[w(L)² + w(R)²]')
note('<b>Check seven again.</b> Read w(3) = 3 and w(4) = 2 from page 2. The right side is 1,029 + 16 − 3 − 26 = 1,016. Divide by 8 and you get 127. At n = 0 the ends overlap, so count just the starting atom.')
end()

page(8,'THE OEIS RULE','Why does the rule begin at 15?')
para('Increase n by 12. Each half increases by 6. The six labels repeat, and the difference between the halves stays the same. Only the square of n changes in our shortcut.')
band('a(n + 12) − a(n) = 63n + 378','This holds from n = 1 onward. Compare the first three jumps.')
rect(M,y,width,106,soft)
for xx,word in [(45,'FROM'),(132,'TO'),(236,'SUBTRACTION'),(380,'JUMP')]:
    txt(xx,y+19,word,9,'Bold',muted,'r' if xx==380 else 'l')
for j,(x,z) in enumerate([(4,445),(12,516),(24,591)]):
    yy=y+41+23*j
    txt(45,yy,'Shell '+str(j+1),12)
    txt(132,yy,'Shell '+str(j+13),12)
    txt(236,yy,f'{z} − {x}',11.5,'Math')
    txt(380,yy,str(z-x),13,'Bold',teal,'r')
y+=118
sub('The jumps grow by exactly 63')
para('The gap from 441 to 504 is 63. So is the gap from 504 to 567. The equation above guarantees this keeps happening. That means each new jump equals twice the last jump minus the one before it. Writing out those three jumps gives the OEIS recurrence, a rule using earlier counts.')
para('The first three valid jumps end at 13, 14 and 15. Going back one more shell would use 380 − 1 = 379 for the jump from 0 to 12. The pattern would need 378.')
note('<b>The one-atom difference matters.</b> The rule predicts 515 at shell 14. Counting gives 516. At shell 15 it gives the correct 591, and the argument now covers every later shell.')
end()

page(9,'PUBLIC VALUE','What can someone do with this?')
sub('Catch a mistake in a crystal model')
para('A program could use the wrong stacking order yet pass its first six checks. Compare the counts below.')
rect(M,y,width,101,soft)
for j,(lab,seq) in enumerate([('Bonds',list(range(8))),('3C diamond',[1,4,12,24,42,64,92,124]),('6H hex site',[1,4,12,24,42,64,92,127])]):
    yy=y+23+28*j
    txt(43,yy,lab,11.8,'Bold',muted if not j else ink)
    for i,n in enumerate(seq):
        txt(146+i*33.4,yy,str(n),11,'Math',ochre if j and i==7 else (muted if not j else ink),'c')
y+=114
para('At seven bonds, 124 would flag a mismatch if you expected 127. This difference was already known. The proof gives a test at any distance. A single match cannot identify a crystal.')
sub('Count without building a huge model')
para('Each half is 500,000. Divide by 6 and the remainder is 2, so both labels equal 2. The corrections cancel. Multiply a million squared by 21 and divide by 8.')
band('2,625,000,000,000 atoms','Exactly one million bonds away in the infinite mathematical model.')
para('<b>Scope.</b> The proof counts connections. It cannot predict strength, electrical behavior or defects. Lean checked the mathematical argument. A separate program checked the first 101 shells. A person still needs to review the model and attribution.',11.7,8)
para('James Baker, OEIS A403066. The companion proof has full references. Priority remains open because a 1991 paper was only partly accessible.',10.6,3)
end()
c.save()
