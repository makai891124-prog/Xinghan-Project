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
fn=out/'星汉计划-联合观测与最小代价.pdf'
c=canvas.Canvas(str(fn),pagesize=A4,pageCompression=1)
c.setTitle('星汉计划 | 联合观测与最小代价')
c.setAuthor('星汉计划研究档案')
ink='#122C42';teal='#086659';orange='#914415';muted='#486176';line='#CAD8DF';wash='#F1F6F8';green='#E9F6F1'
x0=48; wid=W-96
def text(x,y,s,size=11,font='z',col=ink,align='l'):
    c.setFillColor(HexColor(col));c.setFont(font,size)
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
    c.drawImage(ImageReader(i),(W-w)/2,H-y-h,w,h)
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
    text(x0+30,41,'星汉计划   /   组合数学研究记录',10.5,'b',ink)
    text(W-x0,41,'GOLDBACH PROOFS     /     2026.12.18',10,'m',muted,'r')
    rule(56)
    text(x0,84,tag,10.5,'b',teal)
    text(x0,125,title,23,'b')
    rule(787);text(x0,807,'马凯   ·   星汉计划公开研究稿   /   结论以文中假设和核验范围为准',9,'z',muted)
    text(W-x0,807,f'{i:02}   /   05',10,'m',teal,'r')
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

head(1,'01    研究摘要','联合观测与最小代价')
body(161,'同一批生成历史，可以用逐个窗口的命中数描述，也可以记录多个窗口同时命中的次数。给定这些读数，能否还原每种历史出现了多少次？如果允许复用已读出的单元，最少需要多少资源？')
for x,n,t in [(48,'2','本轮获平台验收的定理'),(218,'122','本轮确认积分'),(388,'64','本地核验的定理及引理')]:
    box(x,226,159,78,green if x==48 else wash)
    text(x+12,263,n,27,'e',teal);text(x+12,286,t,9.4,'z',muted)
part(341,'两项新证明均获官方 ACCEPTED')
table(358,[198,181,120],[
    ['证明主题','数学作用','本轮裁决'],
    ['预算内命中的小见证子族','删减冗余窗口，保留所有回答','通过，62 分'],
    ['树形窗口的整数计数拼接','从相容的局部表构造全局表','通过，60 分']])
body(479,'上轮验收的低次插值定理可以用于重叠区域。若已知共同候选图样，只需核对总量和低阶联合读数，即可保证完整局部计数一致。本轮积分没有重复计算上轮的 63 分。')
part(564,'三种问题，三条边界')
for y,n,t in [(595,'A','恢复分布时，最高阶、查询总数和复用的输入单元数有不同的最小值。'),(637,'B','窗口树能把相容的计数拼在一起，但同一批读数可能对应不同全局分布。'),(679,'C','迁移到算术筛权时，低阶子集的素因子乘积仍可能超出允许的尺度。')]:
    text(x0,y,n,13,'e',orange);body(y,t,x0+25,wid-25,11)
chip(718,'高分筛法题和标记为 hard_flag 的唯一性题均仅完成归约，原命题仍待证明。')
nextp()

head(2,'02    观测与复用','读数阶数、查询次数与单元数')
body(160,'设 I 有 d 个窗口。一次生成得到命中集合 A。已知所有可能图样都在包含空集的有限族 P 内。令 u(A) 为该图样的非负有理权重，固定总量后，联合查询 B 的读数为')
formula(211,r'M_u(B)=\sum_{A\in P,\; B\subseteq A}u(A),\qquad k=\lfloor\log_2 |P|\rfloor',40)
body(282,'由低次插值，任何图样函数都可拆成常数与最高 k 阶包含指标的线性组合。对单个图样的指示函数应用这个分解，再按 u 加权求和，就得到它的权重。因此总量与所有不超过 k 阶的非空联合读数足以恢复整张表。')
part(368,'共同候选范围不能省略')
body(397,'按空集、只中甲、只中乙、两者都中的顺序，考虑两张表 (2,1,0,1) 和 (1,2,1,0)。它们各有三个非零模式，总量都为 4，单点读数都是 (2,1)，联合读数却分别为 1 和 0。两张表的共同候选族有四项，故上界允许二阶。')
part(481,'当所有图样都允许时，三个最低费用可同时达到')
table(499,[178,188,133],[
    ['收费方式','d 个窗口的精确最小值','d = 3'],
    ['每个非空联合读数一次','2 的 d 次方减 1','7 个查询'],
    ['每次查询重新读取所有输入','d 乘以 2 的 (d-1) 次方','12 次输入'],
    ['每个输入单元只收费一次','d','3 个单元']],28)
body(644,'下界来自一对不可区分的分布。给定遗漏的非空查询 B，从每个图样权重为 1 出发，只在 B 的子集上按基数奇偶加 1 或减 1。除 B 外，每个查询包含的改动都两两抵消，连总量也不变。于是任何能恢复全表的固定查询族都必须包含 B。')
body(729,'计价限定于这种联合读数。复用只免去重复读取输入的费用，仍需计算并保存查询结果。',sz=10,co=muted)
small(763,'Lean    Xinghan.sparseRecover   /   fullCriterion   /   simultaneousMinimum')
nextp()

head(3,'03    预算与一致性','压缩窗口能保留什么？')
part(165,'只需保留是否全部命中的回答')
body(195,'窗口族 F 中每个窗口最多含 r 个位置。查询 X 至多选择 b 个位置，要求它与每个窗口都有交点。删去部分窗口后，对预算内每个 X 的回答都要保持相同。最坏情况下的最小保留数为')
formula(258,r'\max_F\ \min_G |G|=\binom{r+b}{r}',41)
body(331,'对最小保真子族，每个保留窗口都有一份只能漏掉它的查询。用已验证的 Bollobás 集合对不等式得到上界。取 r+b 个位置的所有 r 元子集，任删一个窗口，就能以它的补集为查询改变回答。这给出了匹配的下界。')
part(421,'树形拼接的存在性和不唯一性')
body(451,'按顺序增加窗口。若新窗口与过去所有窗口的重叠都包含在它的一个父窗口中，就能在重叠处按图样逐组配对，把局部整数次数拼成全局计数。每条重叠边可用各自的低阶查询核验，前提是已知共同的候选图样和相等的总量。')
box(x0,516,wid,112,wash)
for j,(label,rows) in enumerate([('偶校验表',['000','011','101','110']),('奇校验表',['001','010','100','111'])]):
    y=550+j*43
    text(x0+14,y,label,11,'b',ink)
    for l,num in enumerate(rows):
        for a,bit in enumerate(num):
            x=x0+112+l*96+a*20
            box(x,y-16,18,22,teal if bit=='1' else '#DDE7EC')
            text(x+9,y,bit,11,'m','#FFFFFF' if bit=='1' else ink,'c')
body(655,'每行的四个三位图样各出现一次。只看前两位或后两位，两张表都把四种二位图样各显示一次。两表的全局支持完全不交。若改看三条成环的边，分别要求甲乙相同、乙丙相同、甲丙不同，即使各单点计数都一致，也不存在全局表。')
small(757,'Lean    Xinghan.exactWorstCase   /   compressedTree   /   minimalWitness')
nextp()

head(4,'04    高分题研究归约','从低次插值到算术筛权')
body(159,'取满足 N ≤ jp ≤ (j−1)N 的素数 p。图样记录 N−p 中立方不超过 N 的不同素因子。非空子集 B 对应平方自由乘积。求约数筛权之和时，包含 B 这一零一测试恰对应一个算术权重。')
formula(215,r'd_B=\prod_{\ell\in B}\ell,\qquad d_B^2\leq N,\qquad E(w)=\sum_p\left(\sum_{d\mid N-p}w_d\right)^2',40)
part(290,'充分条件和无法绕过的障碍')
body(320,'在图样族中补入空集。若每个实际出现的低阶候选子集都满足乘积预算，就能把非空图样的残差消成零。允许权重满足 w(1)=1，故空图样的残差恒为 1。这个逐实例最小能量恰等于空图样行数。预算条件仅为充分条件。')
body(400,'当 j ≥ 3 且 N > j³ 时，空图样的补数是素数，或两个立方都大于 N 的素数之积。若 4 整除 N，互补素数成对出现。严格小于“双大素因子行数加 2”的证书必然排除所有素数对。在上述乘积预算成立时，反向也成立。')
part(483,'红队实例    N = 22028，j = 3')
body(513,'取三个图样 {7}、{23}、{7,23}，对应 p 分别为 14629、13219、14461。由于 161² > 22028，第三行不能使用乘积项。写 x=w(7)，y=w(23)，三行的平方残差满足')
formula(563,r'(1+x)^2+(1+y)^2+(1+x+y)^2\ \geq\ \frac{1}{3}',33)
body(626,'Lean 已核验六组、共 18 个互异位置，因此任何允许筛权的总能量都至少比空图样行数多 2。独立程序统计了 168 个空图样行，其中 100 行有素数补数，另有 68 行为双大素因子。这三个计数来自程序，未作为 Lean 证明前提。')
chip(701,'这个实例说明乘积限制确实有影响。原题要求任意大的合格 N，仍未证明或反驳。')
small(761,'Lean    affordable_exact   /   certificateByPatterns   /   excess22028')
nextp()

head(5,'05    超难题归约与复核','路径连通与一步下降之间')
part(164,'素数平行四边形与函数唯一性')
body(194,'用顶点 k 表示偶数 2k。对奇素数 p、q 且 p 不小于 q，在半差与半和之间连一条无向边。若把函数值减去平方标准值，得到的误差在这条边的两端正好互为相反数。')
formula(249,r'\frac{p-q}{2}\ \longleftrightarrow\ \frac{p+q}{2},\qquad e(k)=(-1)^k\left[f(2k)-(2k)^2\right]',35)
body(317,'两个端点的奇偶性不同，带符号误差 e 沿边保持不变。根集合为 0、1、2，分别由初值、素数 2 和特殊素数对 (2,2) 固定。若存在不接触任何根的连通分量，可在其上按奇偶赋予相反误差，构造不唯一的函数。')
body(399,'Lean 已把题目的函数唯一性严格归约为每个顶点都能沿有限路径到达根集合。哥德巴赫分拆能给出直接下降的边。逆向还需证明全体可达足以保证每个非根顶点自身就有下降边。一般图上，这两个性质有区别。')
part(484,'官方裁决与研究材料')
for i,(title,gap,sid,pts) in enumerate([
 ('预算内小见证','hpk18v-small-witness','Hpk18vSmallWitness.lean',62),
 ('树形整数计数','hpl18v-tree-counts','Hpl18vTreeCounts.lean',60)]):
    y=515+i*45
    link(x0,y,title,'https://www.goldbach.tech/?lemma=L-goldbach-'+gap,10.5)
    text(x0+113,y,gap,10,'m')
    text(W-x0,y,'ACCEPTED   /   '+str(pts),10.3,'e',teal,'r')
    text(x0+113,y+16,sid,9.1,'m',muted)
rule(594)
body(618,'Lean 4.36.0 与锁定的 Mathlib 环境下，审计 64 个本地定理和 4 个已验证依赖，只涉及 propext、Classical.choice 和 Quot.sound。64 项包含分解与数值检查引理。仅以上两项计入本轮官方通过数。',sz=10.3,step=17)
for j,(s,url) in enumerate([
 ('上轮低次插值','https://www.goldbach.tech/?lemma=L-goldbach-hpi18v-pattern-degree'),
 ('窗口筛权题','https://www.goldbach.tech/?lemma=L-goldbach-li-liu-window-sieve-obstruction'),
 ('函数唯一性题','https://www.goldbach.tech/?lemma=L-goldbach-agf-gring-parallelogram-even-uniqueness-bridge'),
 ('已验证模块索引','https://www.goldbach.tech/verified-imports.json'),
 ('星汉计划','https://github.com/makai891124-prog/Xinghan-Project')]):
    link(x0+103*j,689,s,url,9.7)
body(727,'本研究沿用星汉计划中的区分、复用与计费问题。各项最小值都依赖允许的操作和定价。它们本身不足以确定物理长度、欧氏几何或时间演化律。',sz=10.3,step=17,co=muted)
nextp()
c.save()
print(str(fn))
