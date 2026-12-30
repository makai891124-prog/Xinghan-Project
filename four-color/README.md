# 能在同一张地图上省下两次颜色吗？

**星汉计划 · 观测与四色**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化、制图与复核。

**第一次接触四色问题？**　从[《从一个点到一张四色地图》](guide/)开始。试着跟踪一个点，看看同样两次换色，为什么它有时动两次，有时一次也不动。[PDF 第 27–29 页](guide/guide.pdf)和[离线互动版](https://raw.githubusercontent.com/makai891124-prog/Xinghan-Project/refs/heads/main/four-color/guide/interactive.zip)的实验 01 讲的是同一张图。

**[从空白地图选颜色原点](plane/)**　同一张地图，同样标出三个面，为什么换个位置就能把偏移全部消去？[手算 15 个面](plane/README.md) · [局部回返与三层展开](plane/PROOF.md) · [从非零容斥系数恢复所有开关](plane/COEFFICIENTS.md) · [为什么六个开关会同时亮不起来](plane/CAPACITY.md) · [从三份部分记录补回四色](plane/FRAMES.md) · [奇路径与五色交换](plane/LANES.md) · [十格钟和整数高度](plane/TEN.md) · [方向与第五色](plane/MINTY.md) · [同一个五边形换一份内部记录](plane/FIVE.md) · [两次投影与四分之一](plane/PROJECTION.md) · [二十步回返与移动空位](plane/HEX.md) · [错一条边，怎样换色修好](plane/SPANNING.md) · [临时添一条边看清抵消](plane/EXTRA.md) · [一条路与九分之一](plane/NINTH.md) · [每三步至少翻倍](plane/DOUBLING.md) · [任意长度的边界路径](plane/DISK.md) · [从双色连通恢复总数](plane/KERNEL.md) · [带位置标记的容斥系数](plane/MASKS.md) · [图的奇偶检验](plane/SIGNALS.md) · [两处挖空再补回](plane/SIDES.md) · [从指定着色出发的双色路](plane/SPIN.md) · [五处双色路与补色的等价](plane/SIGNED.md) · [两棵树与方向开关](plane/TREES.md) · [按第一位分层](plane/LAYERS.md) · [整体计数与单个例子](plane/DENSITY.md) · [局部统计的限度](plane/CORRECTION.md) · [两侧同一行](plane/SEAMS.md) · [五边形上的两个圈](plane/CIRCLE.md) · [匹配与奇偶](plane/MATCHING.md) · [先指定两组](plane/TWO_TESTS.md) · [每条边占三分之一](plane/THIRDS.md) · [三组、五组与恰好取等](plane/ODD_BUDGET.md) · [五条出口的中间值](plane/FIVE_PORTS.md) · [互动演示](plane/five_ports.html) · [匹配份额与回返](plane/SHARE.md) · [只差一次换色](plane/PROBES.md) · [两段共用几色](plane/COMMON.md) · [菱形的带符号计数](plane/DIAMOND.md) · [十点外圈](plane/CROWN.md) · [从原图到分离](plane/APEX-DISK.md) · [四点分隔](plane/SQUARE-SEAM.md) · [从度数出发](plane/LIGHT-RINGS.md) · [五点分隔](plane/INTERNAL-SIX.md) · [两次收缩](plane/TWO-ARCS.md) · [逐行配对补色](plane/PAIRING.md) · [可预先指定一个原点的证明与剩余目标](plane/ORIGINS.md)。任意地图上的同时平衡仍是缺口。

**[同一张网，错开一步](../reductions/2026/gln_boundary/CLOCK.md)**　144 种着色，为什么同步看会全暗？[亲手挪点](../reductions/2026/gln_boundary/index.html) · [整数秩与同步读数](../reductions/2026/gln_boundary/SeamClock.lean) · [复算](../reductions/2026/gln_boundary/results.json)。

**[同一张网，哪些圆点能挪走？](../reductions/2026/gln_boundary/README.md)**　五条接缝，60 种平衡排列。两边各认出 30 种，怎样分辨它们是否相同？[看双控制的量词和两个上限](../reductions/2026/gln_boundary/PROOF.md) · [复算挪点前后](../reductions/2026/gln_boundary/transport.py)。

**[记录都还在，为什么灯灭了？](marked/future.md)**　同一张网有 18 份相容记录。改变一侧的接法，只留 12 份，39 个位置反而亮了 26 处。[动手选两条边](marked/future.html) · [哪些区别可以在共同扩张时合并](marked/future-proof.md)。

**第十五次推演 · [同一张网，两侧怎样认出彼此？](marked/README.md)**　[动手试六盏灯](marked/lights.md) · [四张圆盘，五个括号](marked/foam.md) · [两侧共用同一张图](marked/splice.md) · [移动一簇坐标](marked/elimination.md) · [点数的精确门槛](marked/moments.md) · [同一颗点为什么亮了](marked/panel.md) · [核对具体证书](marked/pilot.md) · [为什么还要记一个负号](marked/action.md)。一般非零构造仍未解决。

**四方带的同面插入**　[四盏灯的实验](marked/belt.html) · [从头读](marked/belt.md) · [任意圈数的证明](marked/belt-proof.md)。先准备四套放点读数，就能应对这种网的任意一次同面横档插入。两圈起四位最少。四位能编十六个号码，和四色定理的四种颜色含义不同。

**在旧图上预报一步**　[先固定设计](marked/guard-plan.md) · [48 张图与逐边证明](marked/guard-results.md)。只加一次面相邻检查，首轮成功从 43 张到 46 张。另两张的追加尝试单独报告。

**同一处开口，最少要记多少？**　[交互实验](marked/contact.html) · [从初中数学读起](marked/contact.md) · [证明](marked/contact-proof.md) · [复核](marked/contact-checks.md)。固定封口和接法，三边合测恰需区分 11 类，只测一条指定边恰需区分 4 类。每次只回答能否点亮，辨认三边类型预先排好要八问，随答案调整只要五问。

**如果我听错了一次**　[亲手改一次回答](marked/fault.html) · [第九问的两种解释](marked/fault.md) · [公式与 Lean 证明](marked/fault-proof.md)。允许回答说反一次，随回答调整恰需十问，预排恰需二十四问。推到任意次错误，并比较一问发一位或两位的不同代价。

**远处换了一步，哪里看得见**　[六段开关与九宫格](marked/span.html) · [从一行读起](marked/span.md) · [任意长度的证明](marked/span-proof.md) · [复核](marked/span-checks.md)。同一张长网上，每一行的亮格数都没变，每改一段却恰有 48 对位置翻转。固定两点总能得到 1，三列可逐边还原颜色，四列可还原全表。适用范围限于文中的构造。

**听错一次，还能认回整条链吗**　[六段错报实验](marked/echo.html) · [十问手算](marked/echo.md) · [证明](marked/echo-proof.md) · [复核](marked/echo-checks.md)。同一张网，把中心两面的操作一起转动，两个远处的选择就能互相比较。六段最多听错一次，随回答调整从 13 问降到 10 问，预排从 18 问降到 11 问。两种操作有共同非零标记。

**方向也藏起来以后**　[一张网和八张表](marked/frames.html) · [为什么配色也要九问](marked/frames.md) · [任意长度](marked/frames-proof.md) · [复核](marked/frames-checks.md)。原网固定，八种方向全有共同亮点。配一份两面相容的颜色与求整张表，在无错自适应和任意错报上限的预排规则下，最少提问次数相同。

**沿面走四步**　[同一张网换一个已知位置](marked/shore.html) · [两道十一位题](marked/shore.md) · [任意多组](marked/shore-proof.md) · [复算](marked/shore-checks.md)。在同面观察下，十七段中把一个已知位置从第 17 段换到第 6 段，未知总数仍为十一，容许一次听错时最少自适应问数从十五增至十六。

**两端一起看**　[同一张答卷的两种过去](marked/reach.md) · [任意长度的距离与抵消](marked/reach-proof.md) · [复算](marked/reach-checks.md)。有一族面长至多十的平面网，近处任意多点的整份多项式都为零。两端各点一次可以读到 1。即使看完全部原点标量，仍有任意多种不能共用相容配色的封口。

**多放一个点**　[互动问答](marked/tangent.html) · [手算六种结果](marked/tangent.md) · [平移与一次变分](marked/tangent-proof.md) · [独立核验](marked/tangent-checks.md)。留着完整多项式时，三种封口、$m\ge1$ 个接头，四点问不出所有开关。五点时每段问一次恰好够认回整份历史，交出相容配色也需要同样多的问题。五点的原点值仍为零。

**两个六次幂**　[同一张图](marked/residue.md) · [独立约束怎样进入求值](marked/residue-proof.md) · [复核](marked/residue-checks.md)。给定同一张网的两份操作记录，可以不先固定颜色就直接选点，也可以从一个系数恢复全部次数的多项式。一般图上如何先选到成功的记录还未解决。

**把颜色合成黑白**　[为什么是边 39](marked/sector.md) · [球面与奇偶](marked/sector-proof.md) · [重新拼出曲面](marked/sector-checks.md)。固定一组黑白读数后，只有全由球面组成的组才可能对原点作贡献。每个球面要奇数个点还是偶数个点，可以从二元行关系直接算出。

**白边引路，黑边读数**　[自己选](marked/flat.html) · [手算 14 张照片](marked/flat.md) · [最少八组与偶圈](marked/flat-proof.md) · [先锁 96 张图](marked/cuts-plan.md)。成对放点时，能沿较小一半走到唯一一张的条件已经可以证明。单球面组若要一起挡住所有两点观察，非空时至少要八组。

**九十六张新图**　[两种选点办法](marked/cuts-results.md) · [事前方案](marked/cuts-plan.md) · [逐张验证](marked/cut_certificates.py)。首轮两条规则各解出 90 和 92 张，合在一起解出 94 张。另两张提高上限后也有点表。

**任意长棱柱上的回返**　[挪一个点](marked/wheel.html) · [纸笔算六步](marked/wheel.md) · [证明与计数](marked/wheel-proof.md) · [Lean 入口](marked/wheel-checks.md)。同一列上两份回返的整数差始终保持。固定镜像封口后，每个圈长都有一个直接可写的非零点表。

**两种动作合用能多做什么**　[实验 16](marked/segment.html) · [三道门](marked/segment.md) · [充要条件](marked/segment-proof.md) · [复核](marked/segment-checks.md)。同一棱柱上，列内重放看累计高度，交换整列看每列和库存，两者合用只剩总数和单列上限。确定片段、已知预算与形式异或各有自己的最小记忆。

**足球上十个点放在哪里**　[拿箭头试一次](marked/twig.md) · [证明](marked/twig-proof.md) · [实边记录与核验](marked/twig-checks.md)。对只含二元横档的简单圆盘图，若最大度至多三，非零读数存在恰好等价于没有四团。先选点再用 7,200 份相容薄片赋值复算足球。一般分解仍待构造。

**空盘不动，还能救吗**　[实验 17](marked/football.html) · [读十二面体](marked/pivot.md) · [满行秩证明](marked/pivot-proof.md) · [复核](marked/pivot-checks.md)。只要依次处理空盘时每步至多碰三行，余下的点数就能用二元消元确定。足球上挪一次点的 163 种情形中有 38 种能保留空盘补救。

**两次失手，原来是同一张图**　[事前计划](marked/disk-plan.md) · [对照与纸笔例子](marked/disk-results.md) · [单独重放](marked/disk_verify.py)。用 DAS 的两段决策树选择留空的圆盘。较大的 96 张新图中，固定组合 90 张换四次名字都能通过，其中只有一张四次交出同一份实物点表。

**再空一张，能走通吗**　[实验 18](marked/wide.html) · [九行纸笔题](marked/wide.md) · [等式](marked/wide-proof.md) · [复核](marked/wide-checks.md)。一组相加为零的行若只碰一张待空盘，就能消去它，无论它总共碰多少行。多步可以交错。第 181 张图上再空一张有三种成功、五种不可能，各有 Lean 核验。

**第六次，猜得准吗**　[实验 19](marked/exchange.html) · [逐项手算](marked/exchange.md) · [定理](marked/exchange-proof.md) · [复核](marked/exchange-checks.md)。同一张 16 顶点平面网、四条固定实边，两种拆法在起点和一次换位上都报 1，挪两次才读到 0 和 1。证明何时一圈足够，给出任意两两读数表的最短分解。

**回路已知，还要问几次**　[实验 20](marked/tours.html) · [八份手算记录](marked/tours.md) · [证明](marked/tours-proof.md) · [复核](marked/tours-checks.md)。固定一张网的三条实边和拆解头两步，后续可实现全部八种三位读数。给出所有回路积后，选点或确定全暗，最坏仍要两次直接观测。接入三个既有项目的 Lean 证明。

**原点走了，什么留下**　[实验 21](marked/origin-walk.html) · [四步手算](marked/origin-walk.md) · [双控制的证明](marked/origin-proof.md) · [复核](marked/origin-checks.md)。从跳换视角的记录恢复一张共同位置表。所有闭路的二倍有向面积与步数同奇偶，可用一次逐点开关修复为四色。三角形覆盖时原标签已须合格，普遍存在性仍待证明。

**同一列、两只钟和一条带点边**　[改步子](marked/latitude.html) · [从五边形读起](marked/latitude.md) · [证明](marked/latitude-proof.md) · [给十二面体放点](marked/needle.html) · [奇数保证](marked/needle.md) · [复核](marked/latitude-checks.md)。奇数圈长、任意正层数的纬线图，最少修复每层一处。五列全斜走时，位置五步回，方向与位置二十步同回。从尺寸构造形变读数为 1 的标记，一般图仍待解决。

**能回头时要多记住多少？**　[给过去加存档](marked/recall.html) · [两本日记](marked/recall.md) · [推导与 Lean](marked/recall-proof.md) · [复核](marked/recall-checks.md)。同一张纬线图先定总层数，再问一盏复原灯能分开几种过去。五列走完 20 步，余 5 步分 9 类，余 6 步分 10 类。任意未来下，存档间隔给出最少记忆量，查明完全未知的过去最坏要 19 问。

**被跳过的那一步**　[替记录员接着走](marked/selector.html) · [先读六步](marked/selector.md) · [判据与证明](marked/selector-proof.md) · [复核](marked/selector-checks.md)。在同一张纬线图上，只改一处，二值筛选记录对所有共同未来都相同，复原灯仍能分开。精确求出第一处可能混淆、最早相反灯号与逐步补记的最少位数。

**两条环，九组虚线**　[在立方体上选点](marked/ribbon.html) · [手算](marked/ribbon.md) · [一般证明](marked/ribbon-proof.md) · [复核](marked/ribbon-checks.md)。给定完美匹配，余图全为偶环时，每环一点恰好达到保证汇总非零的实线标记下界。对同一张点表，把全部匹配的票相加取奇偶，精确复原这一次读数。一般图上选出合适匹配仍是难点。

**移动原点和共享虚线**　[两圈共用五条线](marked/mirror.html) · [五个问题](marked/questions.html) · [四格入门](marked/mirror.md) · [最少提问](marked/questions.md) · [一般推导](marked/mirror-proof.md) · [核验](marked/mirror-checks.md)。任意给定完美匹配，只在偶环各预放一点，奇环全空，随后只调虚线点数，保留原问题的非零存在性。允许自由接续时精确需要十七种记录，自适应最坏五问，固定九问。尚未从平面性推出所有环都相容。

**同一批过去，接住所有未来**　[立方体实验](marked/branch.html) · [入门](marked/branch.md) · [证明](marked/branch-proof.md) · [复算](marked/branch-checks.md)。从三端口表直接给出总点数全局最少的非零回返点表或判定全灭。无需输入匹配和着色。在有 k 条待接边的切口，每次筛完至多保留 3ᵏ 份真实方案。没有从平面性排除全灭。

**菱形环的两道关**　[亲手挪一点](marked/diamond.html) · [入门](marked/diamond.md) · [证明](marked/diamond-proof.md) · [核对](marked/diamond-checks.md)。每一段的方向余数都非零，全图点数还须被三整除。在形变恒等回返中，m 段的最低费用是向上补到 3 的倍数。由段数直接构造全部亮表，最少点数在连通简单无桥平面三价图中也无统一常数上限。

**三线切口各留一至两份同价点表**　[把 11 号换成 10 号](marked/triple.html) · [手算](marked/triple.md) · [证明](marked/triple-proof.md) · [复核](marked/triple-checks.md)。左右各算一份最省方案，再问有无同价异相备选。这样就能在任意合规三线切口拼回全图最少点数的形变读数，或证明该图所有点表都为零。没有证明所有无桥平面输入都成功。

**同一图里的两种记忆**　[把两份点表放在一起](marked/listen.html) · [手算](marked/listen.md) · [推导](marked/listen-proof.md) · [复算](marked/listen-checks.md)。立方体只动三根接线有 10 类历史，继续改动内部有 243 类。每份新题从相同旧表的独立副本出发，所有预先定好的亮灭题中 24 问和 54 个新增点同时最少。

**听过再问，十二问与二十四点**　[六次全灭，知道了什么？](marked/hear.html) · [纸笔跟算](marked/hear.md) · [上下界](marked/hear-proof.md) · [复算](marked/hear-checks.md)。同一张未知立方体点表，每问从独立副本开始，允许听完再改题。识别 243 种记忆的最坏问数从 24 降到 12，且不能更少。有一套十二问方法最多再添 24 点。

**二十四点的下界**　[十二盏灯都分不开的三个人](marked/fare.html) · [手算](marked/fare.md) · [证明](marked/fare-proof.md) · [复算程序](marked/fare.py)。立方体上最多问十二次，最坏至少要添二十四个点。两组对所有单点题给出相同答案的人，会强迫后面的提问变贵。两个下界都有真实输入见证。

**多给一问，最坏时少花一点**　[逐步对照](marked/trade.html) · [手算、证明和复算](marked/trade.md)。立方体上的记忆若每份最多花二十三点，最坏问数恰好十三。两套策略各自辨认全部 243 种记忆一次，都是 2,500 问，点数合计相差二。

**六个面，五次提问**　[亲手试](marked/faces.html) · [从四次全灭读起](marked/faces.md) · [双向推导](marked/faces-proof.md)。已知立方体旧点总数除以三余二时，81 种记忆对应 31 张单点答卷。保证见亮和保证还原答卷都恰好要求选边连通六面。即使逐步选边，最坏也要问五次才见亮。

**再问一百次，能省下一个点吗？**　[调两种预算](marked/floor.html) · [入门](marked/floor.md) · [完整证明](marked/floor-proof.md)。在立方体的 243 种记忆上，不限制有限提问次数，最坏也要 23 点。两项预算同时可行，当且仅当能容纳 12 问 24 点或 13 问 23 点。

**我们听到同一道题了吗？**　[试换预算](marked/aim.html) · [八种题意](marked/aim.md) · [证明和复算](marked/aim-proof.md)。26 问 60 点时两人都说能认出来。把预算换成 12 问 23 点，能分开四种不同的预算响应。Lean 给出全部 217 对的精确范围，并用两份真表说明同判的任务仍要核对交付目标。

**亲眼看见和推算出来，差几问？**　[自己选一份](marked/mean.html) · [手算](marked/mean.md) · [完整证明](marked/mean-proof.md)。同样的立方体，已知旧点总数除以三余二，单点题最坏都要五问。把 81 种记忆各试一次，保证见亮、恢复答卷、两者兼顾分别最少 143、399、405 问。

**出现最多的一份，一定最值得等吗？**　[自己改次数](marked/prior.html) · [手算](marked/prior.md) · [最小性与复核](marked/prior-proof.md)。在同一立方体上，完整填卷最少花五倍总人次减去最大可早交组的人次。137、140、143 号始终得问到第五次。只求一次亮时，任何办法都能压到五条边逐一试，每人都不会更慢。

**八轮之后，丢了哪一位？**　[切换两组人](marked/census.html) · [手算](marked/census.md) · [证明与复核](marked/census-proof.md)。同一批立方体答卷反复试，每轮见亮即停，只记匿名人数。恢复 31 格实际人数最坏恰需八轮，恢复奇偶恰需九轮。给出的前八轮只丢一位，它管着四格。还给出一人换卷却看似从未换卷的反例。

**看几处就够了？**　[自己拨立方体](marked/ports.html) · [手算](marked/ports.md) · [两个精确档位](marked/ports-proof.md)。对连通三价网，分两岸时须选半数顶点，分不成两岸时恰好少一个。这里要决定所有满足三边求和约束的转向。入选数向上补到三的倍数就给出实边点数上限。两岸图保证能亮，其余图的未选转向仍可能覆盖所有选择。

**转一转，能听到更多吗？**　[三个实验](marked/turn.html) · [六次换卷的手算](marked/turn.md) · [双控制的证明](marked/turn-proof.md)。在立方体单点见亮实验中，固定问法最坏多花 8 问，随机选朝向能把最坏平均差降到 4.5 问。达到这条线的任意有效五问都被迫共用一种前四问结构。即使转遍所有方向，模二和模三的盲区仍在。

**那张卷真的出现过吗？**　[亲手换一次](marked/window.html) · [三张卷的例子](marked/window.md) · [任意次数的证明](marked/window-proof.md)。同一人在第 4 轮后从卷 5 换成卷 25，九轮记录却可唯一认出卷 21。若容许至多一次改变，保证固定解释曾真实出现，完整人数恰需十五轮，奇偶恰需十七轮。仍不能保证最后一刻。

[读数学推导](proof.md) · [读观测与迁移](observer.md) · [看 Lean 源码](Lean/Study.lean) · [查验每条定理](checks/proofs.tsv) · [回到年末对谈](../reflections/2026/README.md)

> **研究进度**　这次尝试没有得到绕开构型分类的一般四色证明。Lean 已验证一般五色定理、四色有时必要、若干情形的四色延拓，以及一般四色与一个五邻点命题的双向等价。后者仍需独立证明。这里的缺口属于本路线，经典四色定理已有证明。

**从这里读起**　[对谈里的标价问题](valuation-atlas.md) · [五点互动](kernel.html) · [符号筛选的主文](kernel-field.md) · [平方读数的结论](odd-square.md) · [能先指出一条边吗](shared-edge.md) · [互补两侧](outer-classes.md) · [动手换簇](paired-rim.html) · [至少三处](weak-sides.md) · [长奇环](weak-gap.md) · [升到高维](higher-view.md) · [两面四方向](four-directions.html)

**原点簇与双控制**　[阶段记录与四张互动图](origin-notes.md) · [图形怎样限定转轴](common-frame.md) · [由转角回到三角面](triangle-origin.md)

### [第十四次推演　把四个色名都收走，观察者还需要看见什么？](frame-fields.md)

把[原先的观察问题](observer.md)放到同一张面表上。允许每个点独立选零，每张面只留下一个正负号。撤去全表统一的正负约定后，这份报告恰好保留删点支撑内全部同色关系。[逐点还原](local-integrals.md)给出双向的 Lean 证明。要补回中心，须找到一份内点平衡、边界有相邻两零的符号场。

[三簇判据](field-clusters.md)给出一条充分条件。拿三份外圈零点各不相同的记录，逐面相乘，若内点全部仍然平衡，就有出口。反设无出口，则[同一内点必须看到四种组合](triple-fields.md)，四种净量都非零。五席各有实现，尚未证明可以选到三份使乘积在所有内点平衡。[七面小实验](frame-fields.html)可离线换零、翻面、比较三份记录。

[五圈的整数绕数](winding-field.md)给出相邻两零的三阶判据。把两份记录拆成[互补的两簇](blank-faces.md)，其中一簇已经有相邻两零，难处在补齐空面。沿[两组方向穿面行走](edge-directions.md)，在两位读数组成的方形上得到[负二的有向面积等式](signed-area.md)。假定没有出口，固定一份标准实现，从指定的两条圈边之间穿面走过[两个根区的交界](root-strip.md)，任何一条跨根边都不能省去。

[两簇间的逐点守恒](strip-current.md)允许先消去两侧第三点同簇的边。只要一份标准实现接通 BD 阻挡路，四个指定根就在同一对三角面上相遇，[带符号的交叠表](four-root-current.md)按分量计恰有一个一。[相邻簇对的独立开关](relative-fields.md)精确表达固定第一位的全部重填，[一条割上的两种冲突](silent-cut.md)检验能否让 BD 断开。[九点图](moving-path.md)中每份同边界实现都有阻挡路，却没有一条供全部实现共用的路。[交互图](moving-path.html)可以直接交换读数。

[先只写一位](binary-field.md)把一般四色等价地化成五圈一处取 1、每面有两值、每个内簇含偶数个奇度点。[沿边传递奇偶](odd-flow.md)给出可从旧着色直接读出的边表。[只翻第一位](change-field.md)后，每个新内簇只需检查被切断的旧非零边。怎样始终找到合格的第一位仍然开放。

[每张面只写正二或负二](face-cuts.md)，把补中心等价地化成区域不等式和两个相邻输入。[圈边的等价类](port-pairs.md)与最小索取区给出新的充分条件。若没有出口，固定同一份面和与五圈颜色，[两条不共边的迹](common-routes.md)在全部相容实现中[逐点保持原色](fixed-colors.md)。[九点图](nine-signs.md)中只交换两张相邻面的符号，能否保持全部面和补回中心就不同。[点选面，自己算](two-units.html)。

[相邻面交换](face-switch.md)给出充要判据，也指出让共边置零的增长路线无法启动。[同号邻接](switch-signs.md)把标记接回奇度流，正正与负负对数分别守恒。[共同绕行](switch-routes.md)在交换前的所有实现中付二，交换后每一步都写满。

[两份一位报告](two-readings.md)从点与边的局部读数出发，证明[标记可精确还原](mark-lift.md)，[两处校准后唯一](four-names.md)。撤去点的读数后[每面只挑一条边](one-edge.md)，[按同号簇记账](sign-regions.md)。[整批删标记](trim-marks.md)可以[同时保留所有旧搭配](shared-pairs.md)，一直删到异号相接就能连通全部面。[九点实例](nine-trim.md)可在[互动页](trim.html)复核，仍未证明一般存在性。

[只让空位说话](empty-place.md)回到一簇簇标价。每个三角形添一处空位，[四项的重数随共边保持](four-slots.md)。若只由面报告[任意符号](free-symbols.md)，校准一页后，[唯一的失败证据类型是不同指定之间的一条等值路](pin-paths.md)，自然数报告自动回到四个值以内。[奇数步、隔段次序](odd-fans.md)可在[五角轮](wheel.html)上手试。[三种二分](three-masks.md)可以用同一份染色各自取最小。仍需证明总能选出无冲突报告。

[同一张平面能分出几个名字](same-plane.md)和[互动页](planes.html)比较欧氏距离相同的读数。精确平方长为二时，[有理水平面、斜面、空间](rational-points.md)分别对应二、三、四色。[二进制层](scale-powers.md)受[法向量奇偶](integer-planes.md)约束，[三进制层](three-layers.md)在正交轴间轮换。另一条路只看[四项平方和](moments.md)，把[五进赋值与第一非零位](five-valuation.md)分开，最后[每条边一个二次式](edge-equation.md)就能刻画可四色性。一般平面图的统一构造仍是待证目标。

[从闪烁的一个点到五个符号](valuation-atlas.md)回看原问题。[五点实验](kernel.html)展示[带符号核计数](signed-kernel.md)和[两簇标价](two-free-fields.md)怎样在[三角网](triangle-count.md)上相接。[只读两点](kernel-probes.md)得到[五条对角线的余量](five-diagonals.md)，它等于[四比一总权的十二倍](odd-square.md)。[是否必有正权](kernel-field.md)仍待证明。

[公共边](shared-edge.md)和[角的读数](corner-labels.md)说明，不同的人共用一张图时，每种非零边差都成偶数出现。[改写为选面](face-expansion.md)后，负项总有[不减核重的单删](triangle-toggle.md)。[不同层的计数](layer-balance.md)说明单靠向下删还不够。[边界的两种权](boundary-weight.md)会在[全选时给出不同的结论](last-face.md)。

[边界分簇](outer-classes.md)说明每簇可同时独立赋值。[按簇计重](whole-cluster.md)后，[互补两侧](paired-terms.md)合计的[相对位数](rim-space.md)只能是零、二、四。[六点手算](ring-six.md)与[两侧互动](paired-rim.html)演示[单选的负贡献](one-triangle.md)。[中间层](middle-mass.md)达到下界，尚未证明严格超过。

[五处至少三处](weak-sides.md)能单独亮起，各自同时通过图上所有三角形。[同步翻区](agree-switch.md)只依赖两份报告的异同，[十九点反例](weak-gap.md)划出第二位的限制。另外，[沿角画线](angle-paths.md)可以[数清所有簇](angle-count.md)，把[四色目标](angle-total.md)化成路径权重的不等式，并[消去每份含全同面的报告](one-by-one.md)。

[五份标价](square-loop.md)不能依次拼接成五对并立即闭合。前四对已能拼上时，[回文面](mirror-faces.md)按方向相差两处，[只看两个坐标都接到外圈的部分](rooted-area.md)差额仍在。[实际起点](open-orbit.md)连接到原问题。另一条推导把[逐点异同](two-reports.md)保留到最后，得到[两条乘积等式](four-products.md)。

[把同一个顶点放进高维](higher-view.md)，同时看[六项面积](four-directions.md)，得到[四个模二独立方向](odd-volume.md)。[连续六帧](time-volume.md)迫使四个窗口分成两对，在两个不共边的面上分别回返。[十六点手算](volume-example.md)和[四维互动图](four-directions.html)展示更换起点时的变化。

[五个外沿第三点](five-phases.md)的方向同时翻转，只有[一位可自由变化](free-port.md)。[空间邻接](relative-phase.md)限制相对方向。[整组计数](phase-mass.md)反转前后等重，[奇阶观测](odd-signs.md)必为零，二点相关给出[接回边界的实现数下界](root-signal.md)。

把[同一组的所有实现](ten-grids.md)放进十层表，[按严格多数挑记号](strict-majority.md)。[正负环绕面数相差二](two-defects.md)，[分歧必到内层](inner-choice.md)。[十六点对照](split-example.md)及[可操作的十层表](ten-grids.html)展示单条轨道与全部选择的差别。

[对半事件](equal-events.md)给出两种可能。[展开时间](time-unfold.md)后，负闭路必须[穿过每一层](every-cut.md)，[至少十五条边](cycle-length.md)。[只留在一个点](solo-clock.md)恰好对应两色对半交替，能推出[四周期和两条根路](four-beats.md)。[图上的十五步](one-point-loop.md)说明下界可以取到。

[交替点的每个邻点](nearby-splits.md)都有分歧。两色对半时，层数[恰三或至少五](tight-times.md)。三层邻点映到[时间五圈](fan-five.md)，全为这种邻点的中心合计只能给出[十五的倍数](odd-charge.md)。[五道切口同一个整数](same-turn.md) · [负十五与正二十五的例子](fan-example.md)。

[同一份实现的三点联合读数](three-readings.md)只有两行，[组内双色交换](two-orientations.md)不能互通。在同一份着色中追踪[六种双色路](six-paths.md)，其中两条[同抵一个 A 根](twin-roots.md)。[七个定值](seven-fixed.md) · [两份实现互动对照](root-pair.html) · [五层的联合限制](joint-layers.md)。

[只有两份实现时](two-samples.md)，可用[有向拼接](splice-arrows.md)检查哪些改动必须同行。[互补森林](complement-forest.md)与[自由区域](free-region.md)给出两个方向的证明，推出[自由分量的上界](last-port.md)和[同一份实现中 BC、BD 的无绕路限制](path-pair.md)。

把各层的实现按[两种交界读数](two-gates.md)组织起来，可得[半数上界](half-bound.md)和[联合容量](joined-gates.md)。[读数唯一等价于森林](small-mass.md)。若恰好占半，[途中交换路径](time-splice.md)会迫出[任意改道都遵守的标签](path-label.md)。

按[自由分量](free-axes.md)数出[二次幂重数](power-at-gate.md)。两批方向能否[同时使用](mixed-axes.md)有[接触的充要条件](contact-test.md)。[逐个分支重新计数](branch-total.md) · [十五点例子](contact-example.md) · [联合读数互动表](contact-grid.html)。

[让原点跳跃、坐标轴旋转](moving-origin.md)。[图形与标架的双控制](dual-control.md)给出整簇还原条件。[共边两区](whole-quadrant.md)在同一标架内受到额外限制。换到[边旁的十二架坐标](twelve-frames.md)，可以把[高维分区](frame-product.md)与[沿边回返](walking-closure.md)化为[每面一次居中、两次同向](triangle-origin.md)。[哪些积分随原点抵消](origin-integral.md) · 互动图 [沿边走](origin-walk.html)、[双控制](dual-control.html)、[三次会面](three-regions.html)。

[原点簇与双控制 · 阶段汇总](origin-notes.md)。[两次共同命中](joint-hit.md)与[四次计数的容斥](origin-mass.md)分别给出复原条件。[一条直线的历史上界](axis-budget.md)可以达到。[同时入象限的次序条件](common-frame.md)和[转轴受阻的至多四条见证](direction-cone.md)说明全体图形如何限定视角。一般四色证明仍未完成。

### [第十三次推演　从十二项的四处余量，到五边界上的两个单位](two-halvings.md)

**至多两块时，不再限制对边表长度。** 保留平面五圈、有限支撑、指定边界和有向三角面。若同一边界上的全部合法着色至多给出两张 AD／BC 分组图，就能推出五邻点双重复用。关键的整数边权在每张三角面上和为零，在外圈上却留下两个同向单位。

[单块估计](quarter.md)与[四列同时比较](third.md)进一步证明，在上述至多两块的条件下，至少三分之一的起点会在前五次检查中找到出口。若两块等大，至少一半。若大小比至少四比一，至少五分之三。若三分之一取等，只可能是二比一，大块的同一自由分量决定两向和提前退出。尚未证明有这样的取等实例。

[十二项专篇](twelve-defect.md)独立处理上次的临界情形。[局部补充](local-pair.md)只用两份受阻记录，就在十二项、四个余位、两行都翻向时推出两行净量均为零。[精确计数](exact-slots.md)证明四个旧校正项都是单位，恰有两正两负。合并两行入口并删去接触入口的项后，正负单位减少得一样多。另给出十六项极限下的两份五步出口。

[零项与五次穿越](raw-winding.md)进一步数出原始零项的方向差。四个余位若单独承担非零内项，恰有两个原始零项。对于任意长度，若两份净量都非零，同一分量中必有两个顶点，连接它们的每条内路都跨越六层。在所有受阻行之间，高度只由本位决定保持还是整体翻转。

对任意多块，若无双重复用，任意两块合计至多占全部实现的四分之三。若恰有三块，大小只能是 2∶1∶1，[大块的同一个自由位同时决定去向和来向](same-bit.md)。控制位是 AD 时，每行十步后还须另有 BC 位翻动。控制位是 BC 时，[同一分量上有两处不同的交点](contacts.md)，两小块的面环量合计要求四个净正单位。[按同一顶点继续计数](star-flux.md)，接触控制分量的面至少出现十二次。恰好十二次且邻点沿面连通时，整个控制分量只剩一条边，[两端各有六个不同的 AD 邻点](fan-order.md)。只翻这一位时，公共 A 邻点换根，所有接根 AC 路都经过当行 C 端，BD 阻挡路都经过当行 B 端。[倒退一步后，公共 D 邻点也换根](reverse-roots.md)。[两列次序与六格矛盾](fan-contradiction.md)排除了十二次，面数为偶数，故在邻点沿面连通时至少十四次。AD 控制位在三角形生成闭走的条件下，还要有[同一自由 BC 分量隔开它和五圈，且含至少十个不同顶点的简单圈](ad-wall.md)。在同一三角形生成条件下，三块情形都有[同一个自由 BC 位在大块每行十步后翻向](inner-turn.md)，按五步分组的完整回返轮数是四的倍数。若由 AD 控制，[控制位本身必须保持原向，每个小块的两处接点之间有一条路，五道切口的净量是同一个奇数](ad-return.md)。[十五步出口](fifteen.md)证明三个连续受阻的五步段不能给出 P、Q、P、Q 四列分组。在上述三角形生成条件下，AD 控制分支因此排除。三块反设只剩 BC 控制，两个小块交替出现。对不限块数的完整实现表，十步全受阻且分组回返的起点数乘二，再加前五步已有出口的起点数，至多为总数。

[四组双色路恰好用完所有跨组边](cross-forest.md)。在三角形生成闭走及边界环和等条件下，无双重复用时占全表一半的块每行都有 2n−5 条跨组边。每条边都没有同一对颜色的替代路。对两个独立自由位的四份实现做容斥，两个分量间四类端色的对角和相等。只交换一条边两端的 B、C 时，外邻点之间有三套真实配对。AC 的第四套在临时接合两根后成立，原 B 端满足两根接触条件时恰有一对必须分接两根。

[相同首尾如何确定整列次序](strip-order.md)。单边翻向时两列简单外邻点只要分别共用首尾，就能推出等长和逐位配对，不限制接触面数。第一帧、第七帧各自与对端同读的固定 A、D 邻点至多一个。沿列转到另一端时，同读位置保持，颜色互补，允许两次观察使用不同的行号。

[两端的邻边净次数](integer-shore.md)。任何非零净次数都能推出两条共首尾的实际点列。边上一点初色在大块内固定时，对端邻边可先确定，再分别用两次时间见证，读数和净次数同时反号。

[排除单边控制](single-edge.md)。同一端的总环量 2 强制一条双时刻同读的非零邻边，两端合看却迫使净次数为零。在三角形生成闭走等条件下，三块反设中的 BC 控制分量至少有三个点，两个方向的接触点之一必有第三点相邻。没有接触面数上限，也不需要邻点沿面连通。

[多入口分量的整数守恒](many-entrances.md)。按外部连通块配对，任意一个控制点的有向外邻边净次数由其余控制点合计反号承担。若有三个候选中心，其中必有一点截断另两点之间的分量内路径。若删任一点后其余点仍连通，在固定分组下反号位置唯一，整数绝对值相等。

[最短面表与割点](minimal-surface.md)。不论有多少个入口和割点，选好一张最短面表后，任一固定行、固定分组中的非零外邻边都有唯一非零回应，净次数逐值反号。两次配对回到原来的三个物理点。

[沿相邻面传递一个净单位](unit-faces.md)。最短面表每个面恰有一次同向出现。若有改配，至少四条无向物理对边会改配，至少三条的另一侧有分量外的 BC 顶点。

[两套分组与整翻同步](gate-sync.md)。若大块中内外都有 BC 邻点的 A 点至多两个，D 点也至多两个，整翻选定分量前后与两种分组共四次选中同一张回应面。

[从一行确定全部搭档](all-rows.md)。只需有一行满足交接点上界，就能固定所有行的配对。若发生改配，每行至少有五个交接点。

[表内通路与跨组实边](visible-paths.md)。最短面表内，同层可见点可经表中的边接通，允许单独补一条接根边。任意两端可见的跨组实边必在原表中出现。

[表内邻边相连与六个端点](active-links.md)。若有改配，抵消后至少三处 A 和三处 D 留下非零边，实边至少六条。

[六条边的空间回返](six-cycle.md)与[全行二选一](two-options.md)。余边或端点至多六个时，改配只可能出现在一个有向六圈上。两个同色三点组同步，两个永久分开的点对在每一行的两种分组下都有内路。

[三名可见控制点](small-control.md)时，在上述六边或六端点界下，改配会使接触面至多十张，和两批回返至少十二张冲突。因此搭档固定。

[最短表的邻点与路径](hidden-paths.md)只用平面五圈和最短表就推出可见邻点沿面相连。以可见点为两端，任意顶点限制的可达性都能在表内保留。[着色延拓与十时刻](table-core.md)给出有底色时的双重复用等价和任意轮可见记录相同。在最小反例中，最短表必覆盖全部删心实边。

[整数剥面](integer-disc.md)由最短面表推出可见部分的整数三角形生成，在最小反例中覆盖整个删心图。[可见分组与原图控制位](visible-masks.md)给出更宽的两块出口。只要求最短表上至多两种分组即可。三块反设在每张最短表上都保留原控制位的至少三个点和十四个触面。

[跨表比较](compare-tables.md)证明最短表对任意顶点标记都有最少的对边出现次数。因此三块反设中的控制分量有相同三个顶点出现在每张表里，十四面下界在原表也成立。

[非分离圈](peripheral.md)给出避开指定点的整数环流检验。[五轮构造](wheel-table.md)说明在临界平面图中，若非分离无弦圈都是三角形，可以构造五轮和面表。

[非分离圈的交叠](ring-intersections.md)限制每条边最多属于两个不同的圈。[整数检验表](integer-tests.md)在非势差的读数上至少有两行非零。这两个约束在[补弦、删边与收缩](chord-minors.md)后都能保留，进而排除两个禁子式。

[同一张最短表的五轮归约](real-reduction.md)从一般四色反设构造真实五轮和最短表，证明每个起读位置都有三份两两在内点上分组有别的实现。`four_iff_exit` 证明了与一般四色的双向等价，出口命题仍待证。

[连续三席的四种分组](three-seats.md)进一步收紧这个归约。在无双重复用的反设中，每两个连续换色起点至少一个能在真实内点上读出四种分组。换回物理五圈，有三个相邻位置同时达到这一条件。`four_iff_rich` 给出一般四色与新出口命题的等价。尚未证明所有这些场景都有出口。

[六个起点的间距](six-starts.md)只剩相隔三步。[同一张面](three-gap.md)迫使一份 B B C C 记录，同时在所有相同分组的实现中传递 C。由此得到[严格增长](block-growth.md)。[五圈连续四席](four-seats.md)各有至少四种表内可区分的分组，每一块都严格小于一半。`four_iff_wide` 给出新的等价归约。

[一步后的单行](three-views.md)解释为什么占半数的同组实现一步后各自独占新分组。[十四步的两次回返](fourteen-clock.md)给出只读三帧的整数边权。[错开两步](two-windows.md)用同一条边权证明，沿同一条轨道连续三个起读时刻至多一个在十步后恢复分组。

[离线交互页](two-halvings.html)可逐面检查符号、分配对边位置、试读分支、回看交点三角形、跟踪折返后的净穿越，还能切换两列邻点、核对六格余数。[十五步交互图](fifteen.html)可在一个三角形上改动三份记录。

### [第十二次推演　五个必经点排成两段以后，交点还能藏在哪里？](paired-winding.md)

在两块设定、有向三角面和邻点沿面连通的条件下，若所有起点受阻，固定非 BC 位，同一分量要在两个相反初值下各有非零净量，需要至少十二项。**每张对边表都不足十二项时，推出五邻点双重复用。** 十二项若能双向非零，外项必须都消失，内项同为正一或同为负一。

对任意长度，固定非 BC 初值后，两份受阻记录中本位都十步翻向时，内项相等。若内项非零且本位初值相反，半程 BD 路必须同时遇到另一份记录的两个 AC 根区，至少一个交点在所选五点之外。若末态的非 BC 位也相同，还有六个公共必经点。一般长表的安全初值尚未找到。[交互页](paired-winding.html)可离线比较交界圈、必经次序和两个计数界。

### [第十一次推演　能否在同一份起点中消去所有八项表？](five-cuts.md)

在两块设定、有向三角面和邻点沿面连通的条件下，固定所有非 BC 位后，同一张至多八项的表要在起点及本位单翻起点都受阻时给出非零净量，至多允许一种本位初值。逐位避开它们就能同时处理所有短表。**若各表都至多八项，推出五邻点双重复用。** 这个选择仍允许其他长位任意变化。

一般长表上，十步翻向且内项非零时，第五时刻的每条 BD 阻挡路都必须经过同一条交界圈上的五个指定点。若无双重复用，固定短位后仍有一张至少十项的表在两种本位初值下分别承担奇数倍双绕数。仍未证明内外两项逐行同奇偶。[交互页](five-cuts.html)可离线对照两次拼接和共同选位。

### [第十次推演　多条根路径会合以后，双绕数能否落单？](integer-return.md)

在两块设定与有向三角面条件下，十步翻向分量的净量除以十等于两个整数之和。外项非零且单翻前后都受阻时，任取两份实现中的一对 BD 阻挡路，都必须经过该分量内两种指定的点。内项非零则要求同侧与异侧三角面交界上有一条简单闭路，经过全部十种层级。[交互页](integer-return.html)可离线比较正向、反向、折返和两圈。

加入邻点沿面连通，八项全异侧表若在单翻前后都受阻且净量非零，旧根恰好命中两个不同入口，一个丢失，另一个保留共同路径。这种情形和一般混合长表尚未排除。

### [第九次推演　六条对边，根路径能从哪里进来？](six-edges.md)

在两块设定和有向三角面证书下，同侧与异侧的面可以共用同一条内边的奇偶读数。对任意长度的表，每个受阻起点的分量净量都是十的倍数。三份相关起点受阻时，交叉积是整百倍，排除了 −25。更大的负乘积尚未排除。

若邻点沿面连通，一份受阻记录的六项表只要净量非零，翻动这个分量就能找到出口。若原起点和所有单翻邻居都受阻，全部净绕数由至少八项的表承担。[交互页](six-edges.html)可离线对照唯一入口和第三个顶点的第五时刻分组。

### [第八次推演　四个起点，同一个顶点](shared-vertex.md)

在原有两块设定与有向三角面条件下，若没有双重复用，交叉差分乘积 −25 的两个分量各自都要有至少六条对边，按重数计算。由此排除上轮的四边表障碍。证明允许出现负自环，也不限制自由 BC 分量个数。

加上邻点沿三角面连通的条件，四边表若贡献非零，就要求第五时刻有一条路径，第二时刻这条路径的两端却必须断开。沿同一批顶点往回读产生矛盾。因此每份十步记录的两个净绕数单位只能由长表承担。若全是短表，每份起点都能退出。[交互页](shared-vertex.html)可下载后离线打开。一般长表还没有解决。

### [第七次推演　一条负闭路上的见证，能放进同一个方格吗？](coherent-loop.md)

把每份起点的十步读数放回固定的 AD 对边表。若一个分量的对边恰好排成四步闭路，它至多承担一个正的净绕数单位。任意冻结它，余下分量仍须承担正净量。

若四个自由 BC 分量都满足上述条件，一个非空的异步闭集全受阻且没有负自环，那么每个位都在某个二位方格上连续参与四次交替更新。前两步就见证负二环。一般情况下能否排除这种冲突仍待证明。[四开关实验](coherent-face.html)可下载后离线打开，检验只保留数字条件会丢失什么。

### [第六次推演　每个分量都能保向，能找到同一个起点吗？](joint-return.md)

把十步前后的符号相乘，沿真实换色取逆像，得到同时保向数的容斥公式。给定三角面抵消证书，每份走满两轮的轨迹都让[翻转分量的整数绕数合计为二](return-index.md)。若存在这样的轨迹，就有一个非空方向在超过半数的这些轨迹中变号。

冻结其他位后，若能为实际影响边选到相容的层号和方向，便能推出出口。一般情形下能否排除负闭路仍待解决。[交互例子](return-directions.html)可下载后在本地浏览器中打开，比较两个具有相同单方向计数的抽象映射。

### [第五次推演　两块一样大，哪一种观察还能看出出口？](two-blocks.md)

[十一点图上的两份实现](two-blocks.svg)迫使两路改道，却仍让原来三个投影下的出口系数全部为零。把五步受阻的条件拉回同一份起点，若 BC 仅有两块，其他投影只要还有一个自由分量，该起点就能走出去。靠近指定边界点的自由位还给出一族精确的带符号系数。

[十步回返的三角面障碍](ten-lift.md)　把十次读数压成每个顶点读到 D 的时刻集。若两轮受阻且 B、C 分别复原，三角面的整数环和全是零，外圈却得到 10。证明需要一张额外的三角面抵消证书。同块内 BC 分量仍可翻转，是尚未排除的情况。

### [第四次推演　所有阻挡路能一起堵住每一种选择吗？](fixed-fiber.md)

一个无弦五圈的两份内部实现都能挡住任一色对的直接腾色。再加入旧分量之间的干扰条件，恰好一份通过检验。若每一步重算分量，两份都能补色。一般情形下，三种二值投影精确刻画保边界换色的可达性。任意两份都共享阻挡路的一组实现，若占整份边界表一半以上，就能在本文的平面五轮假设下推出双重复用。

[一个出口，六种读法](tools-of-analysis.md)　用同一个出口函数连接计数、张量收缩、最短路、混合偏导、复系数与正交分解。区分已核验的离散结论和连续分析的纸面推导。

### [第三次推演　阻挡路真的能永远改道吗？](whole-cycle.md)

可以。CK 图的指定轨道有 20 步，全部六对颜色在每一帧都有阻挡路。任意起点每隔五步取出的四个截面，两两没有一条可以沿用的完整 B、C 路。改变所选的分量，从此轨道任一帧至多三步即可补色。[交互图](ck-orbit.html)可下载后在浏览器中打开。另有对一般五圈的容斥判据、闭轨势函数限制和两处缩并的回填定理。

### [第二次推演　五步以后，色名也换回来了，还是原来那幅着色吗？](same-graph.md)

在同一张图上，若五个邻点有实际圈边，删点图可四色而中心始终补不上，那么每份完整着色经过五步交换、统一还原色名后，五个邻点都回到原色，圈外却必有实点变色。每条旧 B、C 路上都能找到这样的点。这给出了一个更弱的补色判据。只要有一条这样的路，其上的圈外旧 C 点被这份边界完全固定，便能补色。我们还不能保证总能找到它。

### 先在同一幅图上试两步

删掉中心，只看五边形与外面两条弧。沿圈读到红、蓝、绿、金、蓝。目标是给中心留出一种颜色。允许选两个色，沿这两色组成的连通分量，把这两个色整块互换。这是 Kempe 交换。

![五环及外弧 ac、ad。初始红蓝绿金蓝，先将 e 蓝换绿，再将 d 金换蓝，中心可填金。](figures/two-moves.svg)

在左图中，红、绿、金三点两两相邻，蓝色的两点合起来也接触其余每种颜色。任选两色，都有一条边的两端用着这一对颜色。若只换这一对，保持合法就必须让这条边仍占着两色。所以**第一步无论怎么选，都不能直接腾色**。

但第一步可以改变第二步的条件。先把 e 从蓝换成绿。此时 d 的邻居只用红和绿，d 可以从金换成蓝。两步都是单点所在的完整双色分量交换。右图中心终于可以填金。

这件事在 [Lock.lean](Lean/Lock.lean#L174) 中用任意一次动作的全称命题和[两次具体操作](Lean/Lock.lean#L330)分别核验。图给出了平面画法，该模块验证边表、着色和操作。这个例子排除了“一步必够”，没有推出“两步总够”。

### 最难的一步发生在哪里？

设删去的中心恰有五个邻点。我们只问邻点中哪些位置同色。颜色名称可以整体更换。

| 五个位置的一次读数 | 合并了什么 | 中心能否补回 |
| --- | --- | --- |
| A B A C D | 第一与第三 | 此着色不能直接补 |
| A B C B D | 第二与第四 | 此着色不能直接补 |
| A B A B C | 第一与第三、第二与第四同时成立 | 可以用 D |

表中是三个色词，不预设它们能由某张给定的图同时实现。前两行各有一份见证，也不会自动产生第三行。

假如存在一个反例，选其顶点支撑最小的反例子式。我们已证明它有五度顶点。任给两个不相邻的邻点，沿中心缩边就能在较小的图上使这两个位置重合，再把着色带回来。**每个允许的同色要求各自能满足。**

要补回中心，五个位置最多只能用三色。必须找到某一份着色，能同时满足两个不同的同色要求。这里允许两个要求共用一个位置，也无需保留先前选定的某一对。我们仍未从图的整体结构推出这份共同见证。

### 哪些是真正由 Lean 证明的？

| 声明 | 结论 |
| --- | --- |
| [`two_of_four`](Lean/ThirteenTwoOfFour.lean#L90)、[`loss_reading`](Lean/ThirteenTwoOfFour.lean#L73) | 两份翻向记录，少于十六项且恰有四个余位，每个符号至少两处同时失效。 |
| [`local_same`](Lean/ThirteenLocalPair.lean#L56)、[`local_sixteen`](Lean/ThirteenLocalResult.lean#L39) | 十二项时最多用三份受阻记录，十四项时最多用四份，就能排除双向非零。 |
| [`exact_four`](Lean/ThirteenOldCount.lean#L89)、[`erased_each_sign`](Lean/ThirteenKeptCount.lean#L98) | 四个旧校正项恰为两正两负。删去可消去集合的相邻出现，正负各少同样多个。 |
| [`twelve_everywhere`](Lean/ThirteenBothCost.lean#L113)、[`two_families`](Lean/ThirteenTwoFamilies.lean#L82) | 两行十二项双非零要求每处都在两行不同侧。加上邻点沿面连通就有两族早期出口。 |
| [`raw_rest_four`](Lean/ThirteenRawTwelve.lean#L33)、[`raw_short_four`](Lean/ThirteenRawTwelve.lean#L50)、[`raw_twelve`](Lean/ThirteenRawTwelve.lean#L66) | 按出现方向细分原始读数，区分三个不同条件下的计数。 |
| [`cross_total`](Lean/ThirteenCrossTotal.lean#L36)、[`fixed_ends`](Lean/ThirteenEndPaths.lean#L61) | 两行交叉相读，把非零净量落实到同一分量的两个第三点。 |
| [`height_one_bit`](Lean/ThirteenOneHeight.lean#L88)、[`end_paths`](Lean/ThirteenEndPaths.lean#L79)、[`central_edge`](Lean/ThirteenMiddlePair.lean#L52) | 受阻行共用六层。每条路在每道分界有一次净穿越，且有共用的中央边。 |
| [`all_quiet_sides`](Lean/ThirteenQuietSides.lean#L76)、[`span_slice`](Lean/ThirteenSpanSlice.lean#L38)、[`long_span_slice`](Lean/ThirteenSpanSlice.lean#L74) | 同时选向。若找不到出口，整个剩余子切片上的每一位都要具备六层分离结构。 |
| [`site_or_exit`](Lean/ThirteenLocalSite.lean#L37)、[`sixteen_dichotomy`](Lean/ThirteenSixteenExits.lean#L85) | 一处严格绝对值损失或相邻五步出口。十六项极限有两份不同的五步出口。 |
| [`nearby_exit`](Lean/ThirteenRankChoice.lean#L109)、[`odd_remainder`](Lean/ThirteenLocalEnd.lean#L52) | 冻结值附近找不到出口时，提取至少十八项的双向奇绕见证。 |
| [twelve_excluded](Lean/ThirteenResult.lean#L153)、[pair_sixteen](Lean/ThirteenSixteen.lean#L414) | 冻结非 BC 位，相反初值双向非零须至少十六项。 |
| [fan_total](Lean/ThirteenFan.lean#L374)、[four_remaining](Lean/ThirteenResult.lean#L134) | 同一扇区的读数给出共同同侧的十二倍内项界，排除十二项中的四处余量。 |
| [rest_or_period](Lean/ThirteenStrict.lean#L395)、[specific_defect](Lean/ThirteenResult.lean#L110) | 入口损失或非零周期。加入三角形填充后，指定一条修正项严格不取等的有向边。 |
| [solve_short](Lean/ThirteenEighteen.lean#L223)、[inner_forced_zero](Lean/ThirteenVanish.lean#L326) | 附加填充时共同处理不足十八项的表。另由两次等分排除反设中的翻向内项。 |
| [view_triangle](Lean/ThirteenDuet.lean#L184)、[flat_index](Lean/ThirteenSealAll.lean#L85)、[sector_rim](Lean/ThirteenSealAll.lean#L58) | 同一实现上的空间与时间约束推出逐面抵消，外圈和为 2。 |
| [pair_double](Lean/ThirteenSealAll.lean#L149)、[two_masks_double](Lean/ThirteenSealAll.lean#L205)、[three_masks](Lean/ThirteenSealAll.lean#L232) | 两个块逐点双向覆盖即有出口。无出口时同一边界至少需要三张分组图。 |
| [pair_gap](Lean/ThirteenGap.lean#L46)、[quarter_out](Lean/ThirteenGap.lean#L126)、[quarter_either](Lean/ThirteenCritical.lean#L187) | 必有一种单点取色在一个方向缺席。任意两块的总量界及等号时的单一自由位。 |
| [one_direction](Lean/ThirteenTrio.lean#L152) | 恰有三块时，大小之比为 2∶1∶1，两个小块共用大块的一个自由位决定去向或来向。 |
| [`Panel.same_lock`](Lean/ThirteenLock.lean#L127)、[`Panel.quarter_both`](Lean/ThirteenJointBit.lean#L150) | 两次五步共用一批中间实现，两列缺失落在同一位。等号时得到双向等价。 |
| [`Trio.both_directions`](Lean/ThirteenFork.lean#L78)、[`Trio.ten_motion`](Lean/ThirteenLeaves.lean#L82)、[`Panel.ad_needs_second`](Lean/ThirteenMotion.lean#L86) | 大块的分支位在十步后统一保持或翻向，原整数环绕同时要求某个 BC 位翻动。 |
| [`Trio.two_roots`](Lean/ThirteenTwoRoots.lean#L93)、[`Panel.ended_trace`](Lean/ThirteenCrossing.lean#L43) | 若控制位属于 BC，两个小块各要求一处不同的交点。交点和对边两端的十时刻记录同时被锁定。 |
| [`Panel.no_same_sign`](Lean/ThirteenSharedFace.lean#L84)、[`Panel.four_occurrences`](Lean/ThirteenTogether.lean#L79) | 复用同一张面时只能异号相消。合计正贡献的面出现次数恰比负贡献多四次。 |
| [`loss`](Lean/ThirteenStarBudget.lean#L44)、[`six_plus_six`](Lean/ThirteenStarBudget.lean#L108)、[`either_beat`](Lean/ThirteenStarBeat.lean#L80) | 三块的 BC 控制位至少有十二次接触面。取等时两批各六次，所有出现过的控制点在以 B 出发的一批中按同一串十时刻换色。 |
| [`ring_balance`](Lean/ThirteenStarSum.lean#L86)、[`no_two`](Lean/ThirteenStarNoTwo.lean#L73)、[`two_seen`](Lean/ThirteenStarTwo.lean#L101) | 模三与奇偶合读，借助未必列在面表里的实际三角形排除两次入口。面表只剩两个控制点。 |
| [`three_stars`](Lean/ThirteenStarResult.lean#L78)、[`single_edge`](Lean/ThirteenStarTwo.lean#L118)、[`thin_double`](Lean/ThirteenStarResult.lean#L102) | 十二次取等且邻点沿面连通时，控制分量只剩一条边。另给出三块下的充分条件。 |
| [`two_fans`](Lean/ThirteenStarFans.lean#L87)、[`band`](Lean/ThirteenStarBand.lean#L58)、[`forced_pair`](Lean/ThirteenStarForced.lean#L78) | 两端的六邻点次序、整批共用的第一与第七时刻读数，以及单翻时 AC 换根和两类路的必经点。 |
| [`prior_pinned`](Lean/ThirteenReversePinned.lean#L80)、[`sevenAcross`](Lean/ThirteenReverseFlags.lean#L76)、[`paired_roots`](Lean/ThirteenReverseSwitch.lean#L50) | 大块的前驱仍满足跨组接根。三块的十二张接触面取等时，A 和 D 两侧都换根，第七时刻按真实前驱配对。 |
| [`fan_cut`](Lean/ThirteenFanCut.lean#L37)、[`fan_match`](Lean/ThirteenFanMatch.lean#L44)、[`six_read_impossible`](Lean/ThirteenFanArithmetic.lean#L66)、[`three_fourteen`](Lean/ThirteenFanResult.lean#L85) | 两列外邻点要逐位相补，正反方向的等差余数不容许这样的六格。加上奇偶性，三块的 BC 控制分量至少接触十四张面，计重。 |
| [`Panel.no_three`](Lean/ThirteenThin.lean#L70)、[`Panel.reverse_cap`](Lean/ThirteenSlice.lean#L87) | 不预设无出口。两个方向的出发、到达共四列，至多两列能逐点覆盖。若一方向超过两端的一半，反向非空时两端各缺一个取向。 |
| [`Setup.first_quarter`](Lean/ThirteenQuarter.lean#L103)、[`Setup.five_signal`](Lean/ThirteenResponse.lean#L95) | 至多两块时，至少四分之一起点能在前五次检查内离开。选出的块的零频平方占总平方和至少一半。 |
| [`Panel.quarter_sharp`](Lean/ThirteenSharp.lean#L96)、[`Panel.two_modes`](Lean/ThirteenTwoModes.lean#L75) | 四分之一取等的中间推论，现已排除。单自由位决定出口时只有两个非零频率。 |
| [`Panel.no_domination`](Lean/ThirteenDirection.lean#L60)、[`Panel.no_full_arrow`](Lean/ThirteenDirection.lean#L70) | 两端同时逐点覆盖的五步转移不允许有任何反向行。 |
| [`Setup.surface_third`](Lean/ThirteenThird.lean#L62)、[`Panel.two_rates`](Lean/ThirteenThird.lean#L33) | 至多两块时，精确收集全部提前出口，合计至少三分之一。等大两块时至少一半。 |
| [`Panel.common_slice`](Lean/ThirteenBothMajorities.lean#L36)、[`Panel.one_third`](Lean/ThirteenSliceFill.lean#L47) | 总数达到三分之一界时必须二比一，大块的两列共用同一位。 |
| [`Panel.large_pinned`](Lean/ThirteenIsolation.lean#L82) | 占满一侧时，每个跨组双色分量都接到五圈。 |
| [inner_rigid](Lean/TwelveIntegral.lean#L117) 与 [ordered_stable](Lean/TwelveOrdered.lean#L29) | 跨起点的带符号内项守恒，以及允许折返时的两组有序上穿。 |
| [extra_crossings](Lean/TwelveExtra.lean#L42) 与 [six_common](Lean/TwelveSix.lean#L78) | 五点之外的根区交点，另加输出冻结时的六个公共必经点。 |
| [pair_twelve](Lean/TwelveBound.lean#L92) 与 [short_joint](Lean/TwelveOuterFull.lean#L114) | 两个相反初值均能非零时的长度下界，十二项余下的纯内项情形。 |
| [ten_double](Lean/TwelveFinish.lean#L91) 与 [paths_double](Lean/TwelveResult.lean#L107) | 全部表不足十二项时的双重复用，以及适用于任意长度的条件性结论。 |
| [eight_direction](Lean/ElevenDirection.lean#L36) 与 [eight_double](Lean/ElevenDirection.lean#L120) | 固定非 BC 位后，合格起点中短表的非零方向唯一性，以及全表至多八项时的双重复用。 |
| [joint_budget](Lean/ElevenCost.lean#L127) 与 [inner_five](Lean/ElevenJoin.lean#L49) | 两项共享的表长下界与第五时刻的五个必经点。 |
| [both_directions](Lean/ElevenResidual.lean#L57) 与 [sign_double](Lean/ElevenResidual.lean#L84) | 固定短表后，同一张长表的两个初值见证及单侧充分条件。 |
| [integer_balance](Lean/TenBalance.lean#L55) 与 [odd_balance](Lean/TenBalance.lean#L78) | 精确整数分解。净量是二十的倍数当且仅当内外两项同奇偶。 |
| [nonzero_coil](Lean/TenExact.lean#L85) 与 [road_pair](Lean/TenBarrier.lean#L54) | 两类面交界上的十级圈和每一对阻挡路的必要交点。 |
| [oct_pair](Lean/TenOctXHits.lean#L135) 与 [boundary_alternative](Lean/TenDivide.lean#L97) | 八项全异侧表的两个旧命中入口，以及总绕数强迫的两种余项。 |
| [roads_double](Lean/TenDivide.lean#L128) | 满足路径与内圈条件时的五邻点双重复用。 |
| [net_ten](Lean/SixParity.lean#L120) 与 [cross_hundred](Lean/SixIndex.lean#L40) | 任意长表的分量净量是十的倍数，原起点和两个单翻邻居都受阻时交叉积是百的倍数。 |
| [six_zero](Lean/SixLimit.lean#L71) 与 [six_escape](Lean/SixLimit.lean#L76) | 邻点沿面连通时，至多六项的表在本位单翻前后都受阻时归零。原起点受阻且净量非零则单翻后退出。 |
| [long_or_exit](Lean/SixIndex.lean#L95) 与 [six_local_exit](Lean/SixLimit.lean#L132) | 在同一连通条件下，有一个净量为二十倍整数加十的翻向分量。它至少八项，或单翻后有出口。全是六项以内的表则原起点或单翻邻居有出口。 |
| [long_pair](Lean/SharedLimit.lean#L119) 与 [short_no_minus25](Lean/SharedLimit.lean#L63) | 没有双重复用时，−25 的两边都需要至少六条对边。只用有向三角面条件与两块设定。 |
| [local_bridge](Lean/SharedDisk.lean#L51) 与 [must_enter](Lean/SharedDisk.lean#L79) | 非零四边表要求第五时刻的局部路径，并要求时刻 3 的根分量进入闭邻域。 |
| [third_outside](Lean/SharedLink.lean#L124) 与 [disk_zero](Lean/SharedDisk.lean#L100) | 邻点沿面连通时，根分量不能进入，故四边净量为零。 |
| [long_sum](Lean/SharedLimit.lean#L84) 与 [short_double](Lean/SharedLimit.lean#L113) | 在同一邻点连通条件下，长表承担全部绕数。全是短表则能双重复用。 |
| [square_persistent](Lean/SharedExclusion.lean#L30) 与 [no_echo_exit](Lean/SharedExclusion.lean#L86) | 只要求有向面表，全表受阻时四边列的绝对值固定。全是四边表且无负自环则有出口。 |
| [paired_loops](Lean/CoherentLoop.lean#L160) 与 [jump_of_ne](Lean/CoherentLoop.lean#L56) | 在同一互达闭集中联立真实激活和越过额度的激活。净量变化可定位到一条实际 AD 简单闭走及其时刻差异。 |
| [square_frozen_exit](Lean/CoherentJoint.lean#L49) 与 [frozen_count](Lean/CoherentFreeze.lean#L302) | 冻结四边分量的充分条件和可用参数的精确计数。 |
| [square_orbit](Lean/CoherentFace.lean#L94) 与 [anchor_exit](Lean/CoherentJoint.lean#L150) | 四位取等时的连续负二环与局部标定判据。 |
| [freeze_one_fails](Lean/CoherentModel.lean#L92) | 在抽象四开关模型中任意冻结一位仍有负二环。 |
| [sharp_example](Lean/Lower.lean#L83) | 四点完全图符合本工程平面性定义，可用四色，三色不够。 |
| [planar_edges](Lean/Closure.lean#L24) | 至少三点时，边数至多为顶点数的三倍减六。由禁子式条件推出，无须给入欧拉公式。 |
| [five_color](Lean/Five.lean#L90) | 每张满足定义的有限平面图都存在合法的五色着色。 |
| [four_of_low](Lean/Bridge.lean#L73) | 排除五点完全图子式且每个非空子式都有度数至多四的点，便可用四色。 |
| [independent_iff](Lean/Quadrangle.lean#L186) | 两侧满足交替端点不交叉条件的四圈分割，分别匹配两条对角线即可拼色。 |
| [Critical.hub_all](Lean/Chordless.lean#L144) | 在假想的临界平面图中，若五个邻点确实组成五圈，五个起点各有一份带干扰边的着色见证。 |
| [fixed_boundary_permutation](Lean/Fiber.lean#L63) | 在五圈始终不能补色的假设下，五步后统一还原色名，在每个有名边界的实现集合上给出无不动点置换。 |
| [aligned_every](Lean/Residue.lean#L159) | 同一份新着色使每条旧 B、C 路上至少一个圈外旧 C 点变色。 |
| [overlap_role](Lean/OverlapRole.lean#L95) | 前两步与后两步的换色分量并集在圈外必有交点，交点的角色变化受两种情形限制。 |
| [critical_counts](Lean/Consequence.lean#L70) | 对具备上述五圈的假想临界图，删点着色数至少为 240，且为 120 的倍数。 |
| [fixed_iff](Lean/LockedFiber.lean#L118) 与 [same_two_for_all](Lean/LockedFiber.lean#L267) | 例图的完整同边界解集恰有两份，两份均可执行同样两条补色指令。 |
| [decompose](Lean/FiberSize.lean#L120) 与 [minimum_steps](Lean/BitMove.lean#L259) | 按第一位精确分组，同组的受限换色距离等于差异自由分量数。 |
| [actual_iff_readings](Lean/ThreeReadings.lean#L245) 与 [three_weights](Lean/ThreeCount.lean#L101) | 全部保边界 Kempe 操作可由三种共享投影关系接成，三组大小有精确容斥恒等式。 |
| [gap_surgery](Lean/FiberGlue.lean#L40) 与 [obstruction](Lean/FiberGlue.lean#L96) | 对联合阻挡做逐位消元。若整图不能补色，每个可行组都留下事件数多于受限位数的不可删减覆盖。 |
| [pull_diagonal](Lean/ReturnPull.lean#L134) 与 [neg_majority](Lean/ReturnSpectrum.lean#L93) | 用两张实际阻挡表的容斥差数出共同保向的实现，给出过半变号的非空方向。 |
| [signed_ten](Lean/ReturnCharge.lean#L120) 与 [positive_key](Lean/ReturnIndex.lean#L178) | 翻转点周围对边的符号和为负十，至少有一个分量的净贡献对任意局部势都为正。 |
| [core_wins](Lean/ReturnSpectrum.lean#L122) 与 [full_obstruction](Lean/ReturnSpectrum.lean#L188) | 空间筛选后的分量集上，影响边的分层证书足以推出出口。给出若无双重复用必须同时成立的约束。 |
| [opposite_if_bad](Lean/ReturnSeam.lean#L280) | 两块转移若都受阻，中间放开 AD 后仍必须有一对异号的非空交叉方向。 |
| [response_zero_for](Lean/NoSpectrum.lean#L120) 与 [fourth_exit](Lean/JamWitness.lean#L465) | 旧联合检验在三种投影下都看不到出口，改用另一串实际分量交换就能补色。 |
| [minimal_signal](Lean/TwinSignal.lean#L75) 与 [q_core](Lean/StarSignal.lean#L156) | 两块时由跨块交换推出五步出口，并从受阻者在邻域的共同取值计算给定方向的系数。 |
| [integer_lift](Lean/TenLift.lean#L55) 与 [no_ten_bc](Lean/TenChain.lean#L321) | 十步时刻集上的整数边权，三角面与五圈的环和矛盾。 |
| [ten_signal](Lean/TenExit.lean#L109) 与 [joint_obstruction](Lean/TenExit.lean#L148) | 两轮后若仍无出口，给出自由 BC 分量必翻转等一组同时成立的条件。 |
| [lane_hall](Lean/LaneHall.lean#L84) 与 [lane_weight](Lean/LaneWeight.lean#L103) | 由同边界内的五步配对，限制共路子表以及 BC 投影组的大小。 |
| [pivotal_move](Lean/FiberSpectrum.lean#L57) 与 [recover_unique](Lean/SignedUnion.lean#L118) | 非零频率上的容斥和若不为零，可指认改变结果的实际交换，唯一出口的坐标可由单个方向的符号还原。 |
| [profiles_iff_futures](Lean/SeamCount.lean#L443) | 接缝计数表相等，当且仅当允许逐点固定外侧色名的所有指定环境都读到相等计数。 |
| [loop_with_exits](Lean/ExitCK.lean#L100) | 给定的 CK 轨道可无限改道，每一帧均有至多三步的出口。 |
| [no_rim_update](Lean/EscapeCK.lean#L159) | 对这张固定图上的指定命令，当前五点实色无法唯一决定后继五点实色。 |
| [diagonal_iff](Lean/DiagonalSum.lean#L173) | 在五圈完整着色清单上，五条对角线的合并次数之和超过清单长度，恰好等价于可以补色。 |
| [switch_sieve_product](Lean/SwitchSieve.lean#L411) | 内部换色的选择若没有全被阻挡路覆盖，则可补色。每个交事件的计数可写成局部乘积。 |
| [two_site_step](Lean/Surgery.lean#L263) | 指定的两处缩并满足邻接和度数条件时，能从较小子式恢复一份双重复用着色。 |
| [four_iff_five](Lean/Closure.lean#L32) | 一般四色命题与[五邻点复用条件](Lean/Bridge.lean#L110)等价。 |
| [obstruction_iff](Lean/Closure.lean#L66) | 具有指定边界性质的真实障碍图存在，当且仅当一般四色命题失败。 |
| [profiles_iff_futures](Lean/Boundary.lean#L288) | 允许任意外接图时，两段结构的边界同色图样集合完全相同，等价于所有后续着色试验同答。 |
| [quiet_iff_four](Lean/Observer.lean#L82) | 只在拼接后仍平面的有限图上问能否四色，所有合法试验都分不出两块可着色结构，这一全称命题与四色定理等价。 |

这里用无自环无向简单图，允许顶点名字有无限多个，但有边的顶点须由一张有限表覆盖。平面性采用[禁子式定义](Lean/Reduction.lean#L49-L70)。与平面嵌入的对应使用经典 [Wagner 定理](https://www.norbertwiener.umd.edu/Research/lectures/2016/BegueDefense.pdf#page=36)。本工程未在 Lean 中重证该对应，也没有从连续地理区域构造邻接图。

### 怎样复核

使用 Lean 4.37.1、Lake 和自带的 Std。没有 Mathlib 或外部四色库依赖。从仓库根目录运行以下命令。

~~~sh
cd four-color/Lean
lake build
lake env lean Audit.lean
~~~

也可用 Python 3.10 以上版本一次完成构建、索引检查、公理审计和内核重放。首次获取指定的 Lean 工具链可能需要网络。

~~~sh
cd four-color/Lean
python -B -X utf8 verify.py --replay
~~~

[声明索引](checks/proofs.tsv)与[公理依赖表](checks/axioms.tsv)覆盖 13751 条定理和辅助引理。第一轮 271 条，第二次推演新增 245 条，第三次推演新增 226 条，第四次推演新增 311 条，第五次推演新增 285 条，第六次推演新增 155 条，第七次推演新增 173 条，第八次推演新增 227 条，第九次推演新增 153 条，第十次推演新增 84 条，第十一次推演新增 151 条，第十二次推演新增 139 条，第十三次推演新增 3244 条（初稿 280 条，同位分支补充 71 条，交点补充 64 条，定量补充 77 条，四列补充 42 条，局部补充 113 条，精确计数补充 65 条，原始计数与六层路径补充 99 条，三块接触面补充 130 条，六邻点与必经点补充 71 条，反向接根补充 50 条，两列次序补充 74 条，AD 分隔与十级圈补充 189 条，内表与四相补充 79 条，AD 回返与开路补充 77 条，十五步出口补充 70 条，跨组边与外邻点配对补充 122 条，任意长点列补充 70 条，邻边净次数补充 86 条，单边排除补充 102 条，多入口守恒补充 80 条，最短面表补充 60 条，逐面单位补充 78 条，交接点补充 40 条，全行同步补充 61 条，表内通路补充 46 条，邻点连接补充 23 条，余边端点补充 29 条，六圈补充 46 条，跨行二选一补充 36 条，三点控制补充 31 条，最短表的邻点与路径补充 45 条，着色延拓与十时刻补充 34 条，逐边剥面补充 29 条，五圈整数生成补充 18 条，可见分组补充 20 条，控制位识别补充 31 条，面系数补充 23 条，面费用补充 16 条，跨表比较补充 32 条，非分离圈补充 49 条，五轮构造补充 32 条，连通块收缩补充 17 条，圈的交叠补充 22 条，公共边补充 33 条，两行检验补充 37 条，补弦补充 16 条，删边补充 17 条，收缩图读数补充 15 条，行数界补充 22 条，禁子式补充 7 条，五轮场景归约补充 20 条，单行传递补充 38 条，四行可见性补充 15 条，九个信号补充 19 条，十四步窗口补充 12 条，固定背景换色补充 21 条，连续三席补充 13 条，十步换色补充 16 条，十二步错位补充 10 条，错开四步补充 6 条，根区传递补充 17 条，时钟对齐补充 16 条，单面传色补充 10 条，固定角补充 16 条，严格增长补充 10 条，单点决定补充 21 条，连续四席补充 8 条）。第十四次推演新增 2954 条。第十五次推演新增 5133 条（初稿与点数门槛 692 条，共同扩张与跨图迁移 105 条，四方带 101 条，逐边预报 17 条，接合分类与提问 121 条，错报与恢复 75 条，长链与三列解码 143 条，中心转动与纠错 120 条，未知方向与相容输出 113 条，同面与分组 110 条，远端标记 69 条，平移与变分 109 条，约束与幂次 55 条，双色曲面与奇偶 46 条，最小表与偶圈 77 条，实边点表 4 条，棱柱回返 112 条，片段和双控制 123 条，圆盘图选点 82 条，留空判别 107 条，相关行消元 69 条，换位和最短分解 70 条，回返和面积 160 条含 25 条上游复用，移动原点和双控制 130 条，观测架、纬线与选点 213 条，记忆与可见余量 108 条，筛选与逐步补记 73 条，多环与匹配 100 条，移动原点与共享虚线 190 条，逐步保留最低费用 70 条，菱形环 98 条，三线切口 100 条，立方体两种记忆 113 条，听后提问 113 条，提问费用 117 条，十三问 47 条，六面 107 条，两项预算 113 条，题意与判词 45 条，三种平均费用 81 条，任意频数 83 条，匿名人数 112 条，中途换卷 61 条，转动与双控制 218 条，独立转向与放点 161 条）。复核脚本只读取源码、调用 Lean、核对输出。修改证明后可用 `--generate` 更新两张表和 [Audit.lean](Lean/Audit.lean)。重放使用 Lean 自带的 `leanchecker --fresh`，它会从空环境重放导入的声明，需要比增量编译更长的时间。

本次把“不靠计算机辅助分类”理解为不生成或穷举平面图的构型库，不导入可约性证书，不把搜索器的回答作为证明。允许结构归纳、反证、等式改写、自然数线性算术，以及对布尔位和固定小例子的手工分情况。代码中有 `cases`、`simp`、`omega`，也用 `decide` 定义邻点筛选等布尔读数。第五轮在探索阶段用有限计算寻找候选图例和边权，正式证明不用搜索表。第九次推演在探索中对局部十时刻记录做过线性试算、模二消元和稀疏拟合。第十次推演在探索中试算局部时间记录和线性关系以寻找整数势。第十一次和第十二次推演也试算了局部时间记录，正式证明独立于这些试算。第十三次推演用过局部试算、线性规划与稀疏化来寻找候选边权。正式证明把四条关系规则写进 Lean，按端点谓词的析取分支作命题推理，见 [ThirteenFrame](Lean/ThirteenFrame.lean)。[同位分支补充](same-bit.md)的边权用过整数优化寻找候选，正式证明把 14 个关系直积写在 [ThirteenWindow](Lean/ThirteenWindow.lean)，再对端点析取作 88 组局部代换，见 [ThirteenAdvance](Lean/ThirteenAdvance.lean)。[交点补充](contacts.md)在原边权上只改一类有向边，局部引理用到 [14 组端点代换](Lean/ThirteenContinue.lean#L44)。Lean 直接验证局部恒等式和同余式，其中用到 `grind` 等自动化策略。没有使用 `sorry`、`admit`、自定义公理或 `native_decide`。审计只接受 Lean 标准的 `propext`、`Classical.choice` 和 `Quot.sound`。这些检查不负责判断形式定义与人的意图是否相符。

### 与已有证明的关系

[Robertson、Sanders、Seymour 和 Thomas 的介绍](https://thomas.math.gatech.edu/FC/fourcolor.html)说明了 633 个构型和可约性检验在其证明中的位置。另有[已有的 Lean 4 四色项目](https://github.com/corun1024/4ct)说明如何生成、验证可约性证书。这里没有调用这些证明。本文记录星汉计划的一条具体尝试，不主张其中各个数学引理具有文献首创性。

[年末回望](../reflections/2026/README.md) · [项目首页](../README.md) · [署名与许可](../LICENSE-DOCS.md)

建议署名为“马凯，星汉计划，《能在同一张地图上省下两次颜色吗？》，2026 年 12 月”。项目自有研究文稿与图表采用 CC BY 4.0，Lean 与 Python 代码采用 [MIT 许可](../LICENSE)。
