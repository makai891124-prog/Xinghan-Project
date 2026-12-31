# 星汉计划

**观测与构造 · 马凯的研究档案**

Xinghan Project · Observation and Construction

如果没有预先给定长度，只知道两个方向、单元可以复用，以及哪些差别暂时观察不到，能从这些条件中确定什么？为什么接上一段未来，原本看起来相同的两个过程又能被区分？九册报告从这些问题出发，逐步研究计数、记忆、时间相关性与几何标定。

[读第一册](reports/01/pdf/方向、复用与尺度.pdf) · [读第九册](reports/09/pdf/记住过去要占多少个单元.pdf) · [原始文稿](originals/) · [九册原版下载](https://github.com/makai891124-prog/Xinghan-Project/releases/tag/v1.0.0) · [许可证与署名](LICENSE-DOCS.md)

## 写给初学者 · [从一个点到一张四色地图](four-color/guide/)

五边形的五个角用齐了四种颜色。只改一个角，能给中心腾出一种颜色吗？翻到第 5 页，拿一支笔就能试。全书从初中数学讲起，配有 26 个离线实验和 22 道带解答的练习。最后几页讲清这条研究路线已经证明了什么，还有哪一步没走通。

**[读 100 页 PDF](four-color/guide/guide.pdf) · [下载离线互动版 ZIP](https://raw.githubusercontent.com/makai891124-prog/Xinghan-Project/refs/heads/main/four-color/guide/interactive.zip) · [看第一题和选读路线](four-color/guide/README.md)**　解压后用浏览器打开 HTML 即可。

## 从空白地图开始 · [把颜色原点放回地图](four-color/plane/)

给一张地图复制三层，为什么一处偏移不可能单独出现？[从 15 个面手算起](four-color/plane/README.md) · [看 Lean 4 如何证明偏移可以彼此隔开](four-color/plane/Begin.lean) · [剩余方程与文献核查](four-color/plane/SOURCES.md)。让它们同时归零仍待证明。

## 2026 年末回望 · [谁看见了整条直线？](reflections/2026/README.md)

如果你生活在一条直线上，只看见眼前的点亮了、暗了、又亮了，凭什么知道第二次亮起的还是第一盏灯？马凯与 ChatGPT 从这次追问回看 2025 年的 DeepSeek 对话和《宣言》，一路谈到点与度量、四色地图、时间、记忆，以及人为什么愿意信任一面会回答的镜子。

[图文阅读版 PDF](reflections/2026/谁看见了整条直线.pdf) · [九次发言摘录](reflections/2026/voices.md) · [复算文中的例子](reflections/2026/check.py)

## 观测与四色 · [能在同一张地图上省下两次颜色吗？](four-color/README.md)

**[记录都还在，为什么灯灭了？](four-color/marked/future.md)**　同一张网有 18 份相容记录。改变一侧的接法，只留 12 份，39 个位置反而亮了 26 处。[动手选两条边](four-color/marked/future.html) · [哪些区别可以在共同扩张时合并](four-color/marked/future-proof.md)。

**第十五次推演 · [同一张网，两侧怎样认出彼此？](four-color/marked/README.md)**　给十二面体放三个点，为什么挪一个就从 1 变成 0？[纸笔算一遍](four-color/marked/foam.md) · [用六盏灯区分三十条边](four-color/marked/lights.md) · [两种可重复拼接的规则](four-color/marked/splice.md) · [同一点从 0 到 1](four-color/marked/panel.md) · [72 张图与 76 份证书](four-color/marked/pilot.md)。

**四方带的同面插入**　[四盏灯的实验](four-color/marked/belt.html) · [从头读](four-color/marked/belt.md) · [任意圈数的证明](four-color/marked/belt-proof.md)。先准备四套放点读数，就能应对这种网的任意一次同面横档插入。两圈起四位最少。四位能编十六个号码，和四色定理的四种颜色含义不同。

**在旧图上预报一步**　[先固定设计](four-color/marked/guard-plan.md) · [48 张图与逐边证明](four-color/marked/guard-results.md)。只加一次面相邻检查，首轮成功从 43 张到 46 张。另两张的追加尝试单独报告。

**同一处开口，最少要记多少？**　[交互实验](four-color/marked/contact.html) · [从初中数学读起](four-color/marked/contact.md) · [证明](four-color/marked/contact-proof.md) · [复核](four-color/marked/contact-checks.md)。固定封口和接法，三边合测恰需区分 11 类，只测一条指定边恰需区分 4 类。每次只回答能否点亮，辨认三边类型预先排好要八问，随答案调整只要五问。

**如果我听错了一次**　[亲手改一次回答](four-color/marked/fault.html) · [第九问的两种解释](four-color/marked/fault.md) · [公式与 Lean 证明](four-color/marked/fault-proof.md)。允许回答说反一次，随回答调整恰需十问，预排恰需二十四问。推到任意次错误，并比较一问发一位或两位的不同代价。

**远处换了一步，哪里看得见**　[六段开关与九宫格](four-color/marked/span.html) · [从一行读起](four-color/marked/span.md) · [任意长度的证明](four-color/marked/span-proof.md) · [复核](four-color/marked/span-checks.md)。同一张长网上，每一行的亮格数都没变，每改一段却恰有 48 对位置翻转。固定两点总能得到 1，三列可逐边还原颜色，四列可还原全表。适用范围限于文中的构造。

**听错一次，还能认回整条链吗**　[六段错报实验](four-color/marked/echo.html) · [十问手算](four-color/marked/echo.md) · [证明](four-color/marked/echo-proof.md) · [复核](four-color/marked/echo-checks.md)。同一张网，把中心两面的操作一起转动，两个远处的选择就能互相比较。六段最多听错一次，随回答调整从 13 问降到 10 问，预排从 18 问降到 11 问。两种操作有共同非零标记。

**方向也藏起来以后**　[一张网和八张表](four-color/marked/frames.html) · [为什么配色也要九问](four-color/marked/frames.md) · [任意长度](four-color/marked/frames-proof.md) · [复核](four-color/marked/frames-checks.md)。原网固定，八种方向全有共同亮点。配一份两面相容的颜色与求整张表，在无错自适应和任意错报上限的预排规则下，最少提问次数相同。

**沿面走四步**　[同一张网换一个已知位置](four-color/marked/shore.html) · [两道十一位题](four-color/marked/shore.md) · [任意多组](four-color/marked/shore-proof.md) · [复算](four-color/marked/shore-checks.md)。在同面观察下，十七段中把一个已知位置从第 17 段换到第 6 段，未知总数仍为十一，容许一次听错时最少自适应问数从十五增至十六。

**两端一起看**　[同一张答卷的两种过去](four-color/marked/reach.md) · [任意长度的距离与抵消](four-color/marked/reach-proof.md) · [复算](four-color/marked/reach-checks.md)。有一族面长至多十的平面网，近处任意多点的整份多项式都为零。两端各点一次可以读到 1。即使看完全部原点标量，仍有任意多种不能共用相容配色的封口。

**多放一个点**　[互动问答](four-color/marked/tangent.html) · [手算六种结果](four-color/marked/tangent.md) · [平移与一次变分](four-color/marked/tangent-proof.md) · [独立核验](four-color/marked/tangent-checks.md)。留着完整多项式时，三种封口、$m\ge1$ 个接头，四点问不出所有开关。五点时每段问一次恰好够认回整份历史，交出相容配色也需要同样多的问题。五点的原点值仍为零。

**两个六次幂**　[同一张图](four-color/marked/residue.md) · [独立约束怎样进入求值](four-color/marked/residue-proof.md) · [复核](four-color/marked/residue-checks.md)。给定同一张网的两份操作记录，可以不先固定颜色就直接选点，也可以从一个系数恢复全部次数的多项式。一般图上如何先选到成功的记录还未解决。

**把颜色合成黑白**　[为什么是边 39](four-color/marked/sector.md) · [球面与奇偶](four-color/marked/sector-proof.md) · [重新拼出曲面](four-color/marked/sector-checks.md)。固定一组黑白读数后，只有全由球面组成的组才可能对原点作贡献。每个球面要奇数个点还是偶数个点，可以从二元行关系直接算出。

**白边引路，黑边读数**　[自己选](four-color/marked/flat.html) · [手算 14 张照片](four-color/marked/flat.md) · [最少八组与偶圈](four-color/marked/flat-proof.md) · [先锁 96 张图](four-color/marked/cuts-plan.md)。成对放点时，能沿较小一半走到唯一一张的条件已经可以证明。单球面组若要一起挡住所有两点观察，非空时至少要八组。

**九十六张新图**　[两种选点办法](four-color/marked/cuts-results.md) · [事前方案](four-color/marked/cuts-plan.md) · [逐张验证](four-color/marked/cut_certificates.py)。首轮两条规则各解出 90 和 92 张，合在一起解出 94 张。另两张提高上限后也有点表。

**任意长棱柱上的回返**　[挪一个点](four-color/marked/wheel.html) · [纸笔算六步](four-color/marked/wheel.md) · [证明与计数](four-color/marked/wheel-proof.md) · [Lean 入口](four-color/marked/wheel-checks.md)。同一列上两份回返的整数差始终保持。固定镜像封口后，每个圈长都有一个直接可写的非零点表。

**两种动作合用能多做什么**　[实验 16](four-color/marked/segment.html) · [三道门](four-color/marked/segment.md) · [充要条件](four-color/marked/segment-proof.md) · [复核](four-color/marked/segment-checks.md)。同一棱柱上，列内重放看累计高度，交换整列看每列和库存，两者合用只剩总数和单列上限。确定片段、已知预算与形式异或各有自己的最小记忆。

**足球上十个点放在哪里**　[拿箭头试一次](four-color/marked/twig.md) · [证明](four-color/marked/twig-proof.md) · [实边记录与核验](four-color/marked/twig-checks.md)。对只含二元横档的简单圆盘图，若最大度至多三，非零读数存在恰好等价于没有四团。先选点再用 7,200 份相容薄片赋值复算足球。一般分解仍待构造。

**空盘不动，还能救吗**　[实验 17](four-color/marked/football.html) · [读十二面体](four-color/marked/pivot.md) · [满行秩证明](four-color/marked/pivot-proof.md) · [复核](four-color/marked/pivot-checks.md)。只要依次处理空盘时每步至多碰三行，余下的点数就能用二元消元确定。足球上挪一次点的 163 种情形中有 38 种能保留空盘补救。

**两次失手，原来是同一张图**　[事前计划](four-color/marked/disk-plan.md) · [对照与纸笔例子](four-color/marked/disk-results.md) · [单独重放](four-color/marked/disk_verify.py)。用 DAS 的两段决策树选择留空的圆盘。较大的 96 张新图中，固定组合 90 张换四次名字都能通过，其中只有一张四次交出同一份实物点表。

**再空一张，能走通吗**　[实验 18](four-color/marked/wide.html) · [九行纸笔题](four-color/marked/wide.md) · [等式](four-color/marked/wide-proof.md) · [复核](four-color/marked/wide-checks.md)。一组相加为零的行若只碰一张待空盘，就能消去它，无论它总共碰多少行。多步可以交错。第 181 张图上再空一张有三种成功、五种不可能，各有 Lean 核验。

**第六次，猜得准吗**　[实验 19](four-color/marked/exchange.html) · [逐项手算](four-color/marked/exchange.md) · [定理](four-color/marked/exchange-proof.md) · [复核](four-color/marked/exchange-checks.md)。同一张 16 顶点平面网、四条固定实边，两种拆法在起点和一次换位上都报 1，挪两次才读到 0 和 1。证明何时一圈足够，给出任意两两读数表的最短分解。

**回路已知，还要问几次**　[实验 20](four-color/marked/tours.html) · [八份手算记录](four-color/marked/tours.md) · [证明](four-color/marked/tours-proof.md) · [复核](four-color/marked/tours-checks.md)。固定一张网的三条实边和拆解头两步，后续可实现全部八种三位读数。给出所有回路积后，选点或确定全暗，最坏仍要两次直接观测。接入三个既有项目的 Lean 证明。

**原点走了，什么留下**　[实验 21](four-color/marked/origin-walk.html) · [四步手算](four-color/marked/origin-walk.md) · [双控制的证明](four-color/marked/origin-proof.md) · [复核](four-color/marked/origin-checks.md)。从跳换视角的记录恢复一张共同位置表。所有闭路的二倍有向面积与步数同奇偶，可用一次逐点开关修复为四色。三角形覆盖时原标签已须合格，普遍存在性仍待证明。

**同一列、两只钟和一条带点边**　[改步子](four-color/marked/latitude.html) · [从五边形读起](four-color/marked/latitude.md) · [证明](four-color/marked/latitude-proof.md) · [给十二面体放点](four-color/marked/needle.html) · [奇数保证](four-color/marked/needle.md) · [复核](four-color/marked/latitude-checks.md)。奇数圈长、任意正层数的纬线图，最少修复每层一处。五列全斜走时，位置五步回，方向与位置二十步同回。从尺寸构造形变读数为 1 的标记，一般图仍待解决。

**能回头时要多记住多少？**　[给过去加存档](four-color/marked/recall.html) · [两本日记](four-color/marked/recall.md) · [推导与 Lean](four-color/marked/recall-proof.md) · [复核](four-color/marked/recall-checks.md)。同一张纬线图先定总层数，再问一盏复原灯能分开几种过去。五列走完 20 步，余 5 步分 9 类，余 6 步分 10 类。任意未来下，存档间隔给出最少记忆量，查明完全未知的过去最坏要 19 问。

**被跳过的那一步**　[替记录员接着走](four-color/marked/selector.html) · [先读六步](four-color/marked/selector.md) · [判据与证明](four-color/marked/selector-proof.md) · [复核](four-color/marked/selector-checks.md)。在同一张纬线图上，只改一处，二值筛选记录对所有共同未来都相同，复原灯仍能分开。精确求出第一处可能混淆、最早相反灯号与逐步补记的最少位数。

**两条环，九组虚线**　[在立方体上选点](four-color/marked/ribbon.html) · [手算](four-color/marked/ribbon.md) · [一般证明](four-color/marked/ribbon-proof.md) · [复核](four-color/marked/ribbon-checks.md)。给定完美匹配，余图全为偶环时，每环一点恰好达到保证汇总非零的实线标记下界。对同一张点表，把全部匹配的票相加取奇偶，精确复原这一次读数。一般图上选出合适匹配仍是难点。

**移动原点和共享虚线**　[两圈共用五条线](four-color/marked/mirror.html) · [五个问题](four-color/marked/questions.html) · [四格入门](four-color/marked/mirror.md) · [最少提问](four-color/marked/questions.md) · [一般推导](four-color/marked/mirror-proof.md) · [核验](four-color/marked/mirror-checks.md)。任意给定完美匹配，只在偶环各预放一点，奇环全空，随后只调虚线点数，保留原问题的非零存在性。允许自由接续时精确需要十七种记录，自适应最坏五问，固定九问。尚未从平面性推出所有环都相容。

**同一批过去，接住所有未来**　[立方体实验](four-color/marked/branch.html) · [入门](four-color/marked/branch.md) · [证明](four-color/marked/branch-proof.md) · [复算](four-color/marked/branch-checks.md)。从三端口表直接给出总点数全局最少的非零回返点表或判定全灭。无需输入匹配和着色。在有 k 条待接边的切口，每次筛完至多保留 3ᵏ 份真实方案。没有从平面性排除全灭。

**菱形环的两道关**　[亲手挪一点](four-color/marked/diamond.html) · [入门](four-color/marked/diamond.md) · [证明](four-color/marked/diamond-proof.md) · [核对](four-color/marked/diamond-checks.md)。每一段的方向余数都非零，全图点数还须被三整除。在形变恒等回返中，m 段的最低费用是向上补到 3 的倍数。由段数直接构造全部亮表，最少点数在连通简单无桥平面三价图中也无统一常数上限。

**三线切口各留一至两份同价点表**　[把 11 号换成 10 号](four-color/marked/triple.html) · [手算](four-color/marked/triple.md) · [证明](four-color/marked/triple-proof.md) · [复核](four-color/marked/triple-checks.md)。左右各算一份最省方案，再问有无同价异相备选。这样就能在任意合规三线切口拼回全图最少点数的形变读数，或证明该图所有点表都为零。没有证明所有无桥平面输入都成功。

**同一图里的两种记忆**　[把两份点表放在一起](four-color/marked/listen.html) · [手算](four-color/marked/listen.md) · [推导](four-color/marked/listen-proof.md) · [复算](four-color/marked/listen-checks.md)。立方体只动三根接线有 10 类历史，继续改动内部有 243 类。每份新题从相同旧表的独立副本出发，所有预先定好的亮灭题中 24 问和 54 个新增点同时最少。

**听过再问，十二问与二十四点**　[六次全灭，知道了什么？](four-color/marked/hear.html) · [纸笔跟算](four-color/marked/hear.md) · [上下界](four-color/marked/hear-proof.md) · [复算](four-color/marked/hear-checks.md)。同一张未知立方体点表，每问从独立副本开始，允许听完再改题。识别 243 种记忆的最坏问数从 24 降到 12，且不能更少。有一套十二问方法最多再添 24 点。

**二十四点的下界**　[十二盏灯都分不开的三个人](four-color/marked/fare.html) · [手算](four-color/marked/fare.md) · [证明](four-color/marked/fare-proof.md) · [复算程序](four-color/marked/fare.py)。立方体上最多问十二次，最坏至少要添二十四个点。两组对所有单点题给出相同答案的人，会强迫后面的提问变贵。两个下界都有真实输入见证。

**多给一问，最坏时少花一点**　[逐步对照](four-color/marked/trade.html) · [手算、证明和复算](four-color/marked/trade.md)。立方体上的记忆若每份最多花二十三点，最坏问数恰好十三。两套策略各自辨认全部 243 种记忆一次，都是 2,500 问，点数合计相差二。

**六个面，五次提问**　[亲手试](four-color/marked/faces.html) · [从四次全灭读起](four-color/marked/faces.md) · [双向推导](four-color/marked/faces-proof.md)。已知立方体旧点总数除以三余二时，81 种记忆对应 31 张单点答卷。保证见亮和保证还原答卷都恰好要求选边连通六面。即使逐步选边，最坏也要问五次才见亮。

**再问一百次，能省下一个点吗？**　[调两种预算](four-color/marked/floor.html) · [入门](four-color/marked/floor.md) · [完整证明](four-color/marked/floor-proof.md)。在立方体的 243 种记忆上，不限制有限提问次数，最坏也要 23 点。两项预算同时可行，当且仅当能容纳 12 问 24 点或 13 问 23 点。

**我们听到同一道题了吗？**　[试换预算](four-color/marked/aim.html) · [八种题意](four-color/marked/aim.md) · [证明和复算](four-color/marked/aim-proof.md)。26 问 60 点时两人都说能认出来。把预算换成 12 问 23 点，能分开四种不同的预算响应。Lean 给出全部 217 对的精确范围，并用两份真表说明同判的任务仍要核对交付目标。

**亲眼看见和推算出来，差几问？**　[自己选一份](four-color/marked/mean.html) · [手算](four-color/marked/mean.md) · [完整证明](four-color/marked/mean-proof.md)。同样的立方体，已知旧点总数除以三余二，单点题最坏都要五问。把 81 种记忆各试一次，保证见亮、恢复答卷、两者兼顾分别最少 143、399、405 问。

**出现最多的一份，一定最值得等吗？**　[自己改次数](four-color/marked/prior.html) · [手算](four-color/marked/prior.md) · [最小性与复核](four-color/marked/prior-proof.md)。在同一立方体上，完整填卷最少花五倍总人次减去最大可早交组的人次。137、140、143 号始终得问到第五次。只求一次亮时，任何办法都能压到五条边逐一试，每人都不会更慢。

**八轮之后，丢了哪一位？**　[切换两组人](four-color/marked/census.html) · [手算](four-color/marked/census.md) · [证明与复核](four-color/marked/census-proof.md)。同一批立方体答卷反复试，每轮见亮即停，只记匿名人数。恢复 31 格实际人数最坏恰需八轮，恢复奇偶恰需九轮。给出的前八轮只丢一位，它管着四格。还给出一人换卷却看似从未换卷的反例。

**看几处就够了？**　[自己拨立方体](four-color/marked/ports.html) · [手算](four-color/marked/ports.md) · [两个精确档位](four-color/marked/ports-proof.md)。对连通三价网，分两岸时须选半数顶点，分不成两岸时恰好少一个。这里要决定所有满足三边求和约束的转向。入选数向上补到三的倍数就给出实边点数上限。两岸图保证能亮，其余图的未选转向仍可能覆盖所有选择。

**转一转，能听到更多吗？**　[三个实验](four-color/marked/turn.html) · [六次换卷的手算](four-color/marked/turn.md) · [双控制的证明](four-color/marked/turn-proof.md)。在立方体单点见亮实验中，固定问法最坏多花 8 问，随机选朝向能把最坏平均差降到 4.5 问。达到这条线的任意有效五问都被迫共用一种前四问结构。即使转遍所有方向，模二和模三的盲区仍在。

**那张卷真的出现过吗？**　[亲手换一次](four-color/marked/window.html) · [三张卷的例子](four-color/marked/window.md) · [任意次数的证明](four-color/marked/window-proof.md)。同一人在第 4 轮后从卷 5 换成卷 25，九轮记录却可唯一认出卷 21。若容许至多一次改变，保证固定解释曾真实出现，完整人数恰需十五轮，奇偶恰需十七轮。仍不能保证最后一刻。

五个位置上，每一对允许同色的点都能分别找到一份合适的着色。能否找到一份着色，同时兑现两次复用？这次尝试从边界观察出发，用 Lean 4 推出边数界和一般五色定理，证明一般四色与五邻点复用条件等价。**绕开构型分类的四色证明仍未完成。**

**从最初的标价问题重读四色**　[简明导读](four-color/valuation-atlas.md) · [五点互动页](four-color/kernel.html) · [已排除的十二项分支](four-color/twelve-defect.md) · [核计数和四比一](four-color/kernel-field.md) · [能先指出一条边吗](four-color/shared-edge.md) · [互补两侧](four-color/outer-classes.md) · [动手换簇](four-color/paired-rim.html) · [至少三处](four-color/weak-sides.md) · [长奇环](four-color/weak-gap.md) · [升到高维](four-color/higher-view.md) · [两面四方向](four-color/four-directions.html)

**原点簇与双控制**　[阶段记录与四张互动图](four-color/origin-notes.md) · [图形怎样限定转轴](four-color/common-frame.md) · [由转角回到三角面](four-color/triangle-origin.md)

<details>
<summary>展开第四至十四次推演与形式化入口</summary>

[第十四次推演 · 把四个色名都收走](four-color/frame-fields.md)　各点独立选择零点，每张面只报正负。在同一张五边界面表上，撤去整体反号恰好保留支撑内全部同色关系。[逐点对齐与两位积分](four-color/local-integrals.md)把一般四色目标归到两处相邻边界同时归零。[三簇判据](four-color/field-clusters.md)允许共用面。若没有出口，任取异席三份实现，都有[同一内点的四种组合](four-color/triple-fields.md)。一般存在性仍待证明。[动手换零与翻面](four-color/frame-fields.html)

[五圈的整数绕数](four-color/winding-field.md)给出相邻两零的三阶判据。把两份记录拆成[互补的两簇](four-color/blank-faces.md)，其中一簇已经有相邻两零，难处在补齐空面。沿[两组方向穿面行走](four-color/edge-directions.md)，在两位读数组成的方形上得到[负二的有向面积等式](four-color/signed-area.md)。假定没有出口，固定一份标准实现，从指定的两条圈边之间穿面走过[两个根区的交界](four-color/root-strip.md)，任何一条跨根边都不能省去。

[两簇间的逐点守恒](four-color/strip-current.md)允许先消去两侧第三点同簇的边。只要一份标准实现接通 BD 阻挡路，四个指定根就在同一对三角面上相遇，[带符号的交叠表](four-color/four-root-current.md)按分量计恰有一个一。[相邻簇对的独立开关](four-color/relative-fields.md)精确表达固定第一位的全部重填，[一条割上的两种冲突](four-color/silent-cut.md)检验能否让 BD 断开。[九点图](four-color/moving-path.md)中每份同边界实现都有阻挡路，却没有一条供全部实现共用的路。[交互图](four-color/moving-path.html)可以直接交换读数。

[先只写一位](four-color/binary-field.md)把一般四色等价地化成五圈一处取 1、每面有两值、每个内簇含偶数个奇度点。[沿边传递奇偶](four-color/odd-flow.md)给出可从旧着色直接读出的边表。[只翻第一位](four-color/change-field.md)后，每个新内簇只需检查被切断的旧非零边。怎样始终找到合格的第一位仍然开放。

[每张面只写正二或负二](four-color/face-cuts.md)，把补中心等价地化成区域不等式和两个相邻输入。[圈边的等价类](four-color/port-pairs.md)与最小索取区给出新的充分条件。若没有出口，固定同一份面和与五圈颜色，[两条不共边的迹](four-color/common-routes.md)在全部相容实现中[逐点保持原色](four-color/fixed-colors.md)。[九点图](four-color/nine-signs.md)中只交换两张相邻面的符号，能否保持全部面和补回中心就不同。[点选面，自己算](four-color/two-units.html)。

[相邻面交换](four-color/face-switch.md)给出充要判据，也指出让共边置零的增长路线无法启动。[同号邻接](four-color/switch-signs.md)把标记接回奇度流，正正与负负对数分别守恒。[共同绕行](four-color/switch-routes.md)在交换前的所有实现中付二，交换后每一步都写满。

[两份一位报告](four-color/two-readings.md)从点与边的局部读数出发，证明[标记可精确还原](four-color/mark-lift.md)，[两处校准后唯一](four-color/four-names.md)。撤去点的读数后[每面只挑一条边](four-color/one-edge.md)，[按同号簇记账](four-color/sign-regions.md)。[整批删标记](four-color/trim-marks.md)可以[同时保留所有旧搭配](four-color/shared-pairs.md)，一直删到异号相接就能连通全部面。[九点实例](four-color/nine-trim.md)可在[互动页](four-color/trim.html)复核，仍未证明一般存在性。

[只让空位说话](four-color/empty-place.md)回到一簇簇标价。每个三角形添一处空位，[四项的重数随共边保持](four-color/four-slots.md)。若只由面报告[任意符号](four-color/free-symbols.md)，校准一页后，[唯一的失败证据类型是不同指定之间的一条等值路](four-color/pin-paths.md)，自然数报告自动回到四个值以内。[奇数步、隔段次序](four-color/odd-fans.md)可在[五角轮](four-color/wheel.html)上手试。[三种二分](four-color/three-masks.md)可以用同一份染色各自取最小。仍需证明总能选出无冲突报告。

[同一张平面能分出几个名字](four-color/same-plane.md)和[互动页](four-color/planes.html)比较欧氏距离相同的读数。精确平方长为二时，[有理水平面、斜面、空间](four-color/rational-points.md)分别对应二、三、四色。[二进制层](four-color/scale-powers.md)受[法向量奇偶](four-color/integer-planes.md)约束，[三进制层](four-color/three-layers.md)在正交轴间轮换。另一条路只看[四项平方和](four-color/moments.md)，把[五进赋值与第一非零位](four-color/five-valuation.md)分开，最后[每条边一个二次式](four-color/edge-equation.md)就能刻画可四色性。一般平面图的统一构造仍是待证目标。

[从闪烁的一个点到五个符号](four-color/valuation-atlas.md)回看原问题。[五点实验](four-color/kernel.html)展示[带符号核计数](four-color/signed-kernel.md)和[两簇标价](four-color/two-free-fields.md)怎样在[三角网](four-color/triangle-count.md)上相接。[只读两点](four-color/kernel-probes.md)得到[五条对角线的余量](four-color/five-diagonals.md)，它等于[四比一总权的十二倍](four-color/odd-square.md)。[是否必有正权](four-color/kernel-field.md)仍待证明。

[公共边](four-color/shared-edge.md)和[角的读数](four-color/corner-labels.md)说明，不同的人共用一张图时，每种非零边差都成偶数出现。[改写为选面](four-color/face-expansion.md)后，负项总有[不减核重的单删](four-color/triangle-toggle.md)。[不同层的计数](four-color/layer-balance.md)说明单靠向下删还不够。[边界的两种权](four-color/boundary-weight.md)会在[全选时给出不同的结论](four-color/last-face.md)。

[边界分簇](four-color/outer-classes.md)说明每簇可同时独立赋值。[按簇计重](four-color/whole-cluster.md)后，[互补两侧](four-color/paired-terms.md)合计的[相对位数](four-color/rim-space.md)只能是零、二、四。[六点手算](four-color/ring-six.md)与[两侧互动](four-color/paired-rim.html)演示[单选的负贡献](four-color/one-triangle.md)。[中间层](four-color/middle-mass.md)达到下界，尚未证明严格超过。

[五处至少三处](four-color/weak-sides.md)能单独亮起，各自同时通过图上所有三角形。[同步翻区](four-color/agree-switch.md)只依赖两份报告的异同，[十九点反例](four-color/weak-gap.md)划出第二位的限制。另外，[沿角画线](four-color/angle-paths.md)可以[数清所有簇](four-color/angle-count.md)，把[四色目标](four-color/angle-total.md)化成路径权重的不等式，并[消去每份含全同面的报告](four-color/one-by-one.md)。

[五份标价](four-color/square-loop.md)不能依次拼接成五对并立即闭合。前四对已能拼上时，[回文面](four-color/mirror-faces.md)按方向相差两处，[只看两个坐标都接到外圈的部分](four-color/rooted-area.md)差额仍在。[实际起点](four-color/open-orbit.md)连接到原问题。另一条推导把[逐点异同](four-color/two-reports.md)保留到最后，得到[两条乘积等式](four-color/four-products.md)。

[把同一个顶点放进高维](four-color/higher-view.md)，同时看[六项面积](four-color/four-directions.md)，得到[四个模二独立方向](four-color/odd-volume.md)。[连续六帧](four-color/time-volume.md)迫使四个窗口分成两对，在两个不共边的面上分别回返。[十六点手算](four-color/volume-example.md)和[四维互动图](four-color/four-directions.html)展示更换起点时的变化。

[五个外沿第三点](four-color/five-phases.md)的方向同时翻转，只有[一位可自由变化](four-color/free-port.md)。[空间邻接](four-color/relative-phase.md)限制相对方向。[整组计数](four-color/phase-mass.md)反转前后等重，[奇阶观测](four-color/odd-signs.md)必为零，二点相关给出[接回边界的实现数下界](four-color/root-signal.md)。

把[同一组的所有实现](four-color/ten-grids.md)放进十层表，[按严格多数挑记号](four-color/strict-majority.md)。[正负环绕面数相差二](four-color/two-defects.md)，[分歧必到内层](four-color/inner-choice.md)。[十六点对照](four-color/split-example.md)及[可操作的十层表](four-color/ten-grids.html)展示单条轨道与全部选择的差别。

[对半事件](four-color/equal-events.md)给出两种可能。[展开时间](four-color/time-unfold.md)后，负闭路必须[穿过每一层](four-color/every-cut.md)，[至少十五条边](four-color/cycle-length.md)。[只留在一个点](four-color/solo-clock.md)恰好对应两色对半交替，能推出[四周期和两条根路](four-color/four-beats.md)。[图上的十五步](four-color/one-point-loop.md)说明下界可以取到。

[交替点的每个邻点](four-color/nearby-splits.md)都有分歧。两色对半时，层数[恰三或至少五](four-color/tight-times.md)。三层邻点映到[时间五圈](four-color/fan-five.md)，全为这种邻点的中心合计只能给出[十五的倍数](four-color/odd-charge.md)。[五道切口同一个整数](four-color/same-turn.md) · [负十五与正二十五的例子](four-color/fan-example.md)。

[同一份实现的三点联合读数](four-color/three-readings.md)只有两行，[组内双色交换](four-color/two-orientations.md)不能互通。在同一份着色中追踪[六种双色路](four-color/six-paths.md)，其中两条[同抵一个 A 根](four-color/twin-roots.md)。[七个定值](four-color/seven-fixed.md) · [两份实现互动对照](four-color/root-pair.html) · [五层的联合限制](four-color/joint-layers.md)。

[只有两份实现时](four-color/two-samples.md)，可用[有向拼接](four-color/splice-arrows.md)检查哪些改动必须同行。[互补森林](four-color/complement-forest.md)与[自由区域](four-color/free-region.md)给出两个方向的证明，推出[自由分量的上界](four-color/last-port.md)和[同一份实现中 BC、BD 的无绕路限制](four-color/path-pair.md)。

把各层的实现按[两种交界读数](four-color/two-gates.md)组织起来，可得[半数上界](four-color/half-bound.md)和[联合容量](four-color/joined-gates.md)。[读数唯一等价于森林](four-color/small-mass.md)。若恰好占半，[途中交换路径](four-color/time-splice.md)会迫出[任意改道都遵守的标签](four-color/path-label.md)。

按[自由分量](four-color/free-axes.md)数出[二次幂重数](four-color/power-at-gate.md)。两批方向能否[同时使用](four-color/mixed-axes.md)有[接触的充要条件](four-color/contact-test.md)。[逐个分支重新计数](four-color/branch-total.md) · [十五点例子](four-color/contact-example.md) · [联合读数互动表](four-color/contact-grid.html)。

[让原点跳跃、坐标轴旋转](four-color/moving-origin.md)。[图形与标架的双控制](four-color/dual-control.md)给出整簇还原条件。[共边两区](four-color/whole-quadrant.md)在同一标架内受到额外限制。换到[边旁的十二架坐标](four-color/twelve-frames.md)，可以把[高维分区](four-color/frame-product.md)与[沿边回返](four-color/walking-closure.md)化为[每面一次居中、两次同向](four-color/triangle-origin.md)。[哪些积分随原点抵消](four-color/origin-integral.md) · 互动图 [沿边走](four-color/origin-walk.html)、[双控制](four-color/dual-control.html)、[三次会面](four-color/three-regions.html)。

[原点簇与双控制 · 阶段汇总](four-color/origin-notes.md)。[两次共同命中](four-color/joint-hit.md)与[四次计数的容斥](four-color/origin-mass.md)分别给出复原条件。[一条直线的历史上界](four-color/axis-budget.md)可以达到。[同时入象限的次序条件](four-color/common-frame.md)和[转轴受阻的至多四条见证](four-color/direction-cone.md)说明全体图形如何限定视角。一般四色证明仍未完成。

[第十三次推演 · 从十二项的四处余量，到五边界上的两个单位](four-color/two-halvings.md)　[十二项双向非零已排除](four-color/twelve-defect.md)。[四个余位的旧校正项恰为两正两负](four-color/exact-slots.md)，[两行的净量都为零](four-color/local-pair.md)。[原始零项的方向差等于两倍内项](four-color/raw-winding.md)，任意长度下若两向净量均非零，分量内必有两点相隔至少五步。在固定平面五圈、有限支撑和有向三角面条件下，所有同边界实现至多给出两张 AD／BC 分组图时，已推出五邻点双重复用，不限对边表长度。[至少三分之一的起点在前五次检查内有出口](four-color/third.md)。若无双重复用，任意两块合计至多占全部实现的四分之三。恰有三块时，大小只能是 2∶1∶1，[同一自由位同时决定去向和来向](four-color/same-bit.md)。若该位属于 BC，从[两处交点的十时刻记录](four-color/contacts.md)进一步推出[至少十二次接触面](four-color/star-flux.md)。反设取等且邻点沿面连通时，整个控制分量恰是一条边，[每端各有六个不同外邻点，两类路分别必经两端](four-color/fan-order.md)。[控制边两侧的公共邻点分别在正向与倒推一步后换根](four-color/reverse-roots.md)。[两列邻点的六格读数相互矛盾，故此时至少十四次接触面](four-color/fan-contradiction.md)。若该位属于 AD，加入三角形生成闭走条件后，[有另一个自由 BC 分量把它与五圈隔开，且含至少十个不同顶点的简单圈](four-color/ad-wall.md)。上述三角形生成条件下，三块情形都有[一个固定 BC 位在大块每行十步后翻向，全部实现分成等大的四相](four-color/inner-turn.md)。若由 AD 控制，[控制位必须保持原向，每个小块的两接点之间有五道净穿越数相同且为奇数的切口](four-color/ad-return.md)。[十五步出口](four-color/fifteen.md)禁止受阻轨道连续出现分组 P、Q、P、Q，从而在上述三角形生成条件下排除 AD 控制。三块反设只剩 BC 控制，两个小块必须轮流出现。[大块每行的四组双色路恰好用完 2n−5 条跨组边](four-color/cross-forest.md)，单翻后改道必经另一侧。若只交换一条边的 B、C，两端[共首尾的简单外邻点列等长，四套配对逐位同步](four-color/strip-order.md)。仅给一条初色固定、净次数非零的邻边，就能构造两列并推出[两个读数与整数净次数一起反号](four-color/integer-shore.md)。这一约束与总环量 2 结合后[排除整个单边控制分支](four-color/single-edge.md)，控制分量至少有三个点。[多入口的分块整数守恒](four-color/many-entrances.md)给出反号回应点，三个候选中心中至少一个截断其余两个之间的分量内路径。再取[同一张最短面表](four-color/minimal-surface.md)，允许任意割点，每一行的每种分组中，非零回应唯一，净次数严格反号。[沿共边传播证明每张面恰有一个单位](four-color/unit-faces.md)。若 A、D 两类交接点各至多两个，整翻前后与两种分组的[四次配对选中同一张面](four-color/gate-sync.md)。这个条件只需观察一行，即可[确定所有行的搭档](four-color/all-rows.md)。两端可见的跨组实边与相应层的通路均能[放回同一张面表](four-color/visible-paths.md)，临时接根边单列。

[沿相邻三角面接通表内邻边](four-color/active-links.md)后，改配迫使正反抵消后至少有六个端点、六条实边。取等时只有[一个有向六圈](four-color/six-cycle.md)，所有行共享[两种同步选择](four-color/two-options.md)。若控制分量在表内至多三点，[两批十步要求排除改配](four-color/small-control.md)。任意平面五圈的最短面表上，[表外绕路可逐段替换](four-color/hidden-paths.md)，[着色可以接回，十时刻记录逐点相同](four-color/table-core.md)。[整数剥面](four-color/integer-disc.md)证明了可见部分的三角形生成。只要最短表上的分组至多两种，就有双重复用，见[可见分组与原图控制位](four-color/visible-masks.md)。[跨表比较](four-color/compare-tables.md)把十四面下界带回原表。[非分离圈](four-color/peripheral.md)给出指定禁点的整数检验，在三角形条件下可[构造五轮与面表](four-color/wheel-table.md)。[同表五轮归约](four-color/real-reduction.md)已从禁子式平面性接通几何入口。一般四色目标等价于同一张最短面表上五种起读位置各有至少三种真实内部分组时的出口问题，后者仍待证明。[连续三席](four-color/three-seats.md)又把其中三个相邻物理位置的必要条件提高到各有四种分组。[两段十步记录](four-color/two-windows.md)证明，同一轨道上连续三次起读至多一次十步后分组复原。[分组增长](four-color/block-growth.md)又把必要条件推进到[连续四席](four-color/four-seats.md)各有至少四种可区分的分组，每块都严格少于一半。一般四色证明仍未完成。附[离线交互页](four-color/two-halvings.html)。

[第十二次推演 · 五个必经点排成两段以后，交点还能藏在哪里？](four-color/paired-winding.md)　在两块设定、有向三角面和邻点沿面连通的条件下，若每张对边表都不足十二项，已推出五邻点双重复用。固定非 BC 初值，两份受阻记录中十步都翻向的同一分量，其内项连符号都相等。若内项非零且初值相反，半程 BD 路与另一份记录的 AC 根区至少有一次相遇落在所选五点之外。一般长表仍未排除。附[次序与对边计数交互页](four-color/paired-winding.html)。

[第十一次推演 · 能否在同一份起点中消去所有八项表？](four-color/five-cuts.md)　在两块设定、有向三角面和邻点沿面连通的条件下，冻结非 BC 位后可为所有至多八项的表同时选定方向。若全是这样的短表，已推出五邻点双重复用。十步翻向分量的内项若非零，第五时刻的每条 BD 阻挡路都必须经过同一条交界圈上的五个指定点。一般长表的内外同奇偶仍待证明。附[五个必经点交互页](four-color/five-cuts.html)。

[第十次推演 · 多条根路径会合以后，双绕数能否落单？](four-color/integer-return.md)　在两块设定与有向三角面条件下，十步翻向分量的净量除以十，可精确分成外部入口事件的有向和与内部三角面的余项。非零内项要求两类面交界上有至少十个不同顶点的闭路。外项非零且单翻前后都受阻时，每对 BD 阻挡路都要经过指定的两类点。尚未普遍排除奇数倍双绕数。附[十级闭路交互页](four-color/integer-return.html)。

[第九次推演 · 六条对边，根路径能从哪里进来？](four-color/six-edges.md)　在两块设定与有向三角面条件下，任意长度的分量净量都被十整除，三份受阻记录的交叉积都被一百整除。加入邻点沿面连通，六项以内的分量在单翻前后都受阻时净量归零。若净量非零，单翻就有出口。一般四色证明仍未完成。附[六角与十时刻交互页](four-color/six-edges.html)。

[第八次推演 · 四个起点，同一个顶点](four-color/shared-vertex.md)　上一轮四边表临界情形中的负二环已经排除。在两块设定与有向三角面条件下，若不能双重复用，产生 −25 的两个分量各自都需要至少六条对边。若邻点沿三角面连通，短表的净量逐行归零。长表和一般四色归约仍待解决。附[四个时刻的对角路径实验](four-color/shared-vertex.html)。

[第七次推演 · 一条负闭路上的见证，能放进同一个方格吗？](four-color/coherent-loop.md)　让各条影响边共享一个互达的起点集合。在四个自由 BC 分量都满足四边条件、全受阻且无负自环的临界情形，任取一位都能找到另一位，与它在同一方格中连续见证负二环。一般存在性问题仍未解决。附[四开关实验](four-color/coherent-face.html)。

[第六次推演 · 每个分量都能保向，能找到同一个起点吗？](four-color/joint-return.md)　联合容斥可以数出同时保向的起点。若十次检查都受阻，翻转分量的[整数绕数之和必须为二](four-color/return-index.md)。给实际影响边找到相容的层号与方向即可推出出口，能否总做到仍未解决。附[二位交互例子](four-color/return-directions.html)。

[第五次推演 · 两块一样大，哪一种观察还能看出出口？](four-color/two-blocks.md)　[同一张图的两份着色](four-color/two-blocks.svg)让旧检验的系数全为零。把五次观察拉回同一起点，另两种投影的一个自由分量就足以给出出口。再看十步，若有[三角面抵消证书](four-color/ten-lift.md)，两轮都受阻就必须有一个自由 BC 分量翻转。一般两块情形仍未解决。

[第四次推演 · 所有阻挡路能一起堵住每一种选择吗？](four-color/fixed-fiber.md)　固定五圈每个位置的颜色，八点小图的两份内部实现都有六对阻挡路。再观察两次换色之间的干扰，就能分出其中一份出口。附三种投影对实际可达性的精确刻画、容斥与消元的等价判据，以及[算术、张量、几何和分析工具的迁移](four-color/tools-of-analysis.md)。

</details>

[第三次推演 · 阻挡路真的能永远改道吗？](four-color/whole-cycle.md)　在一张有限平面图上，指定换色规则使每个时刻都受阻，20 步后整图复原。换一种走法，从这条轨道的任意一帧出发，至多三步可以补色。附[交互图](four-color/ck-orbit.html)、容斥计数和缩边回填的 Lean 证明。

[第二次推演 · 五步以后，色名也换回来了，还是原来那幅着色吗？](four-color/same-graph.md)　固定一张实际平面图。若五邻点连成圈且中心始终补不上，从任一删点着色出发，五次交换再统一还原色名，五个邻点逐点复原，圈外却必有点变色。沿指定两点之间的每一条旧 B、C 双色路都能检验这处差别。

[数学推导](four-color/proof.md) · [从观测、同一性到闭环](four-color/observer.md) · [Lean 4 源码](four-color/Lean/Study.lean) · [定理索引](four-color/checks/proofs.tsv) · [公理依赖](four-color/checks/axioms.tsv)

## 新辑 · [算术与观测](arithmetic/README.md)

[下载 v2.0.0](https://github.com/makai891124-prog/Xinghan-Project/releases/tag/v2.0.0) · [25 份中文报告](arithmetic/README.md#报告与分轮索引) · [分轮研究稿与代码](arithmetic/index.md) · [已核验的八项关联引理](arithmetic/verified.md) · [复核步骤](arithmetic/REPRODUCE.md)

在两个各有 720 条记录的样本中，80 个格子逐格等大，额外素数在每一层出现的次数也完全一致。改变它与哪些位置同时出现，最小筛权能量就从 144/65 降到 0。这个[换轴实验](arithmetic/r27shape.md)展示了观测频数、交互关系与乘积预算之间的差别。可直接阅读[第 27 轮报告第 7 页](arithmetic/reports/星汉计划-四轴差分与并行奇偶.pdf#page=7)，或在仓库根目录运行以下程序。

~~~sh
python -X utf8 arithmetic/r27swap.py
~~~

新辑从[低次插值](arithmetic/interpolation.md)出发，研究[奇偶判定](arithmetic/r27red.md)、[平行四边形的局部合流](arithmetic/r27hard.md)和[算术张量几何](arithmetic/r26atg.md)，另附[偶数中心带归约](arithmetic/even-band/README.md)及[第 28 轮阶段性引理](arithmetic/r28.md)。**窗口筛权的全权统一下界与平行四边形的逆向蕴含仍未解决。** 原九册共 279 页，新辑 250 页，共 34 份中文报告、529 页。原始文稿另计。

## 归约与构造附录 · [树色高阶变分相消、余特征公寓校准、环临界与零和超盒、观测工具箱、连通边界、谱窗口、伽罗瓦扭转与奇偶菱形](reductions/2026/README.md)

衔接“观测与四色”和“算术与观测”两条主线，收录经 Lean 4.36.0 校验（零 `sorry`、标准三公理）的独立形式化定理、开源库技术图谱、条件归约、精确有理数/整数矩阵复算程序与后续攻关计划书：有限树中心化生成子森林高阶 `Spray` 变分展开的零阶距离全相消、一阶 `Overlay` 背景对消、四阶 `[t⁴]` $4\times 4$ Hankel 行列式精确涌现（$-3\det H_4(\mu)$）与秩 $\le 3$ 调色板盲区定理；非阿基米德赋范域上 Harish-Chandra 余特征抛物权滤过等价性、外幂复合子式 Cartan 斜率提取与 Bruhat–Tits 公寓紧群校准及跨宇宙基数阻碍；环编辑线性代价与截断几何尾和的精确整数临界分界 $k \le br + 2$、双极性无冲突零和超盒与多元多项式仿射 Zariski 闭包拉回；从 `makai891124-prog/gln` 提取的无预设度量幂次比较对数标定、Brooks 颜色跳变群拟同态、四角网络 `RowCut` 横纵双切口恒等、`CatZeroCone` 平坦子锥刚性与精确整数 Jordan–Wigner 费米子反对易算子；有限树的 $2/3$ 连通边界多项式、均匀有根积与双色 Kempe 交替轨道边集唯一划分；局部 Weil–Deligne 酉自对偶单值块的 $q^{1/2}$ Frobenius 谱窗口界与二次对偶 Hilbert 偶次奇偶折叠支配；`BlockRebuildTheoryFixed → ¬ BlockInitialTheoryFixed` 伽罗瓦扭转条件归约；以及 $N=16814$ 前 166 素数的 $\mathbb{F}_2$ 四维零空间与三色菱形 `L1` 管线。独立数学定理与开放原题的平台验收状态严格区分，不含未验收题面源码或私密回执。

**[同一张网，错开一步](reductions/2026/gln_boundary/CLOCK.md)**　144 种着色，为什么同步看会全暗？[亲手挪点](reductions/2026/gln_boundary/index.html) · [整数秩与同步读数](reductions/2026/gln_boundary/SeamClock.lean) · [复算](reductions/2026/gln_boundary/results.json)。

**[同一张网，哪些圆点能挪走？](reductions/2026/gln_boundary/README.md)**　五边形的接缝上原本少于五个点就看不见信号。允许两侧一起转动，五个点都能挪走，读数仍为 1。新附录给出两种条件下的精确界、共同坐标与所有切口的整数守恒。[读证明](reductions/2026/gln_boundary/PROOF.md) · [复核 gln 的 51 个上游模块](reductions/2026/gln_boundary/replay/README.md)。

[树色高阶变分相消与 Hankel 秩盲区](reductions/2026/chromatic_trees_higher_order_hankel/README.md) · [色树重构后续攻关计划书](reductions/2026/chromatic_trees_higher_order_hankel/CONTINUATION_PLAN.md) · [余特征抛物滤过与公寓校准](reductions/2026/hc_cocharacter_apartment/README.md) · [环编辑临界分界与零和超盒](reductions/2026/ring_threshold_zero_sum/README.md) · [`gln` 观测工具箱与技术图谱](reductions/2026/gln_observation_toolkit/README.md) · [连通边界多项式与双色交替配对](reductions/2026/chromatic_boundary_kempe/README.md) · [局部 Frobenius 谱窗口与偶次折叠](reductions/2026/frobenius_spectral_window/README.md) · [伽罗瓦扭转条件归约](reductions/2026/bsd_galois_twist/README.md) · [四比特奇偶菱形与构造管线](reductions/2026/triangle_f2_diamonds/README.md) · [统一复算脚本](reductions/2026/check.py)

## 九册报告

九册共 279 页。点击标题打开 PDF。各册保留当时的 LaTeX 源文件、Lean 4 工程、证明索引和复核材料，能够独立阅读。

| 册 | 中文报告 | 页数 | 主要问题 | 资料 |
|---|---|---:|---|---|
| 01 | [方向、复用与尺度](reports/01/pdf/方向、复用与尺度.pdf) | 23 | 从人类提问到观测等价、加乘、联合恢复与算术张量几何对照 | [源码与复核](reports/01/) |
| 02 | [辨别的代价](reports/02/pdf/辨别的代价.pdf) | 27 | 最小观测代价、平面着色和接续实验 | [源码与复核](reports/02/) |
| 03 | [历史怎样给出尺度](reports/03/pdf/历史怎样给出尺度.pdf) | 27 | 偶数阶差异、共同测地条件与历史拼接 | [源码与复核](reports/03/) |
| 04 | [方向何时生成圆](reports/04/pdf/方向何时生成圆.pdf) | 25 | 换轴规则、任意固定复用次数与方向平均 | [源码与复核](reports/04/) |
| 05 | [从一个比特到两个方向](reports/05/pdf/从一个比特到两个方向.pdf) | 27 | 无碰撞可追溯性、换基反例与变复用次数 | [源码与复核](reports/05/) |
| 06 | [时间怎样选出一把尺](reports/06/pdf/时间怎样选出一把尺.pdf) | 30 | 时间相关性、生成元识别与任意相关历史 | [源码与复核](reports/06/) |
| 07 | [为什么转两次会反向](reports/07/pdf/为什么转两次会反向.pdf) | 36 | 换轴平方、最小补偿与马尔可夫标定 | [源码与复核](reports/07/) |
| 08 | [先知道哪一支，会改变几何吗](reports/08/pdf/先知道哪一支，会改变几何吗.pdf) | 42 | 多步补偿、预告次序与一般格的极限 | [源码与复核](reports/08/) |
| 09 | [记住过去要占多少个单元](reports/09/pdf/记住过去要占多少个单元.pdf) | 42 | 记忆与预测的联合编码、反馈标定与可逆档案 | [源码与复核](reports/09/) |

## 三条阅读路线

- **从原始问题读起**。先看[五份早期文稿](originals/)与[28 条提问转录](reports/01/source/prompts.tsv)。再读第一册第 03 至 12 节，比较提问、早期回答和后来采用的数学模型。
- **从一个可运行的例子读起**。第九册第 07 至 10 节解释为什么持续预测要记住六类过去。第 40 至 41 节给出方格与三角格控制器。用[同一份程序](reports/09/source/controller.py)可以检查两台机器的所有合法跳转。
- **从证明读起**。第八册的 [LatticeLimit.lean](reports/08/Lean/LatticeLimit.lean) 给出一般格的费用极限条件。第九册的 [TypicalGeometry.lean](reports/09/Lean/TypicalGeometry.lean) 重新检查引入预测反馈后的标定，[RiskArchiveLimit.lean](reports/09/Lean/RiskArchiveLimit.lean) 则研究完整回放历史时的存储代价。

## 怎样复核

从仓库根目录执行。前两项仅需 Python 3.10 或更高版本，使用标准库。

```sh
python -X utf8 verify.py
python -X utf8 verify.py --examples
```

第一项检查发布文件、原稿和各册校验清单，第二项还会逐个运行有限实验与控制器。Lean 证明由各册自己的核验程序检查。以第九册为例，需先准备 Git、elan、Lean 4.36.0 和 Lake。

```sh
cd reports/09/Lean
lake exe cache get
python -X utf8 verify.py
```

第九册工程有 128 个证明模块，[818 条公开定理和引理](reports/09/source/proofs.tsv)包含继承的声明，其中 228 条为该册新增。[公理依赖记录](reports/09/source/axioms.txt)随源码提供。各册工程有重叠，跨册数字不可直接相加。首次取得依赖需要联网。排版与其他构建方式见各册 README。

## 研究边界与引用

马凯提出问题和早期思路。原稿含与 DeepSeek 等工具的讨论，后续九册由马凯提出研究方向，OpenAI Codex 协助分析、对抗推演、编程和核验。报告分别标示原始主张、重建模型、纸面论证、有限实验和已形式化结论。Lean 核验覆盖明确写出的命题和假设。几何比较依赖所选操作、允许的观测与收费方式，物理解释有待实验检验。

引用时请标明马凯、星汉计划、册号或研究轮次、标题、节号及所用版本。原九册可引用 v1.0.0，算术新辑可引用 v2.0.0。可下载 [CITATION.cff](CITATION.cff) 与 [九册目录](catalog.json)或[算术新辑目录](arithmetic/catalog.json)。欢迎通过 [Issues](https://github.com/makai891124-prog/Xinghan-Project/issues) 提交反例、复核结果或勘误，注明册号、节号或 Lean 声明名。

原创软件采用 [MIT](LICENSE)，原创报告和图表采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/deed.zh-hans)。历史档案及第三方材料的范围见[许可说明](LICENSE-DOCS.md)。
