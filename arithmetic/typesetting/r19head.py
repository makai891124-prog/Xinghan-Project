# -*- coding: utf-8 -*-
from pathlib import Path
import sys,io,json,re
D=Path(__file__).resolve().parent
import os
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.lib.utils import ImageReader
from matplotlib.mathtext import math_to_image
from matplotlib.font_manager import FontProperties
from PIL import Image
for k,face in {'z':'msyh.ttc','b':'msyhbd.ttc','m':'consola.ttf','e':'calibrib.ttf'}.items():
    pm.registerFont(TTFont(k,str(Path(os.getenv('XINGHAN_FONTS','C:/Windows/Fonts'))/face),subfontIndex=0))
W,H=A4
out=D.parent/'reports'
out.mkdir(parents=True,exist_ok=True)
fn=out/'星汉计划-窄带观测的平方律与对数修正.pdf'
c=canvas.Canvas(str(fn),pagesize=A4,pageCompression=1)
c.setTitle('星汉计划 | 窄带观测的平方律与对数修正')
c.setAuthor('星汉计划研究档案')
ink='#122C42';teal='#086659';orange='#914415';muted='#486176';line='#CAD8DF';wash='#F1F6F8';green='#E9F6F1'
x0=48; wid=W-96
def text(x,y,s,size=11,font='z',col=ink,align='l'):
    c.setFillColor(HexColor(col));c.setFont(font,size)
    for ch in s:
        if not pm.getFont(font).face.charToGlyph.get(ord(ch)): print('FONT',font,ch)
    tw=pm.stringWidth(s,font,size)
    if align=='r':x-=tw
    if align=='c':x-=tw/2
    if x<20 or x+tw>W-22:print('OVERFLOW',s[:36],x,tw)
    c.drawString(x,H-y,s)
def box(x,y,w,h,co=wash):
    c.setFillColor(HexColor(co));c.rect(x,H-y-h,w,h,stroke=0,fill=1)
def rule(y,x=x0,w=wid,co=line):box(x,y,w,0.68,co)
def body(y,s,x=x0,w=wid,sz=11.3,step=19,co=ink):
    row=''
    for ch in re.findall(r'[A-Za-z0-9_]+(?:[.()=,/-][A-Za-z0-9_]+)*[)]?|[\s\S]',s):
        if ch=='\n' or (pm.stringWidth(row+ch,'z',sz)>w-8 and ch not in '。、，）！？》」』”'):
            text(x,y,row,sz,'z',co);y+=step;row=''
        if ch!='\n':row+=ch
    if row:text(x,y,row,sz,'z',co)
    return y
def formula(y,s,h=31):
    buf=io.BytesIO()
    math_to_image('$'+s+'$',buf,prop=FontProperties(size=17),dpi=320,format='png',color=ink)
    buf.seek(0);i=Image.open(buf)
    w=i.width*h/i.height
    if w>wid-20:h*= (wid-20)/w;w=wid-20
    c.drawImage(ImageReader(i),(W-w)/2,H-y-h,w,h,mask='auto')
def part(y,s):text(x0,y,s,14,'b',teal)
def chip(y,s):
    box(x0,y,wid,33,green);box(x0,y,3,33,teal)
    text(x0+12,y+21,s,10.5,'b',teal)
def link(x,y,s,url,sz=10,fo='z'):
    text(x,y,s,sz,fo,teal);w=pm.stringWidth(s,fo,sz)
    c.linkURL(url,(x,H-y-3,x+w,H-y+sz+1),relative=0,thickness=0)
    rule(y+3,x,w,'#80B4AC')
def head(i,tag,title):
    c.bookmarkPage('p'+str(i));c.addOutlineEntry(title,'p'+str(i))
    box(x0,31,12,12,teal);box(x0+15,31,5,12,orange)
    text(x0+30,41,'星汉计划   /   观测复用与窗口筛权',10.5,'b',ink)
    text(W-x0,41,'GOLDBACH PROOFS     /     2026.12.19',10,'m',muted,'r')
    rule(56)
    text(x0,84,tag,10.5,'b',teal)
    text(x0,125,title,23,'b')
    rule(787);text(x0,807,'马凯   ·   星汉计划公开研究稿   /   结论以文中假设和核验范围为准',9,'z',muted)
    text(W-x0,807,f'{i:02}   /   10',10,'m',teal,'r')
def table(y,cols,rows,h=31):
    for i,vals in enumerate(rows):
        box(x0,y,wid,h,ink if i==0 else (wash if i%2 else '#FFFFFF'))
        for j,s in enumerate(vals):
            if pm.stringWidth(s,'b' if i==0 else 'z',10.2)>cols[j]-8:print('CELL',s)
            text(x0+sum(cols[:j])+8,y+h*.64,s,10.2,'b' if i==0 else 'z','#FFFFFF' if i==0 else ink)
        y+=h
    rule(y)
def small(y,s):text(x0,y,s,9.5,'m',muted)
def nextp():c.showPage()













