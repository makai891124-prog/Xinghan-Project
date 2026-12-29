import Five
import Chordless
import Lock
import Quadrangle
import Shadow
import Observer
import Fiber
import WheelPlanar
import OverlapRole
import Book
import ExitCK
import Coverage
import SwitchSieve
import LockedSigns
import FiberSpectrum
import ThreeCount
import LaneWeight
import SeamCount
import NoSpectrum
import TwinOrbit
import TenExit
import ReturnSpectrum
import CoherentJoint
import CoherentModel
import SharedLimit
import SixEntry
import SixIndex
import TenDivide
import ElevenResidual
import TwelveResult
import ThirteenResult
import ThirteenThird
import ThirteenLocalEnd
import ThirteenBothCost
import ThirteenSpanSlice
import ThirteenStarResult
import ThirteenStarForced
import ThirteenReverseSwitch
import ThirteenFanResult
import ThirteenAdResult
import ThirteenInnerResult
import ThirteenPathResult
import ThirteenSignalHalf
import ThirteenCrossSingle
import ThirteenOrderResult
import ThirteenStreamResult
import ThirteenPulseResult
import ThirteenBoundaryResult
import ThirteenSurgeryResult
import ThirteenBridgeResult
import ThirteenSupportResult
import ThirteenSplitResult
import ThirteenTableCoreResult
import ThirteenFibreResult
import ThirteenFillRimResult
import ThirteenCompletionResult
import ThirteenOverlapsResult
import ThirteenFourSeatsResult
import FourteenCreaseResult
import FourteenDirectedResult
import FourteenExchangeDiskResult
import FourteenChangeFieldResult
import FourteenPortReachResult
import FourteenTracePriceResult
import FourteenNineTrimResult
import FourteenGapFanResult
import FourteenThreeScalesResult
import FourteenFiveMomentResult
import FourteenTopLayerResult
import FourteenMiddleMassResult
import FourteenWeakBoundaryResult
import FourteenLongChainResult
import FourteenClockVolumeResult
import FourteenRootSignalResult
import FourteenInsideSplitResult
import FourteenFourBeatResult
import FourteenFanIndexResult
import FourteenJointFanResult
import FourteenLastPortResult
import FourteenGateMarkChain
import FourteenGateSumResult
import FourteenBoundaryOriginResult
import FourteenDirectionConeTest
import FifteenBelt16
import FifteenBelt24
import FifteenBeltTally
import FifteenGuard
import FifteenPreflight
import FifteenContactQuestions
import FifteenContactIdeal
import FifteenContactPairs
import FifteenSpanFixed
import FifteenSpanPatch
import FifteenSpanCover
import FifteenSpanRank
import FifteenEchoTrigger
import FifteenFramePressure
import FifteenPathResult
import FifteenReachHidden
import FifteenJetColor
import FifteenResidueTransport
import FifteenSectorPairs
import FifteenFlatRoute
import FifteenAtEdge
import FifteenWheelPhysical
import FifteenCutBoth
import FifteenTwigDart
import FifteenPivotGraph
import FifteenWideDark
import FifteenExchangeSignal
import FifteenCompassPlanes
import FifteenOriginMark
import FifteenSelectorLamps
import FifteenRibbonSum
import FifteenMirrorSearch
import FifteenMirrorMean
import FifteenBranchFast
import FifteenDiamondAll
import FifteenTripleSolve
import FifteenListenTotal
import FifteenHearDecision
import FifteenHearPrice
import FifteenFareReal
import FifteenTradePay
import FifteenFacesHunt
import FifteenFloorReal
import FifteenTaskScope
import FifteenMeanBest
import FifteenPriorDual
import FifteenCensusTwins
import FifteenWindowAnswer
import FifteenTurnConstraint
import FifteenPortsRun
import FifteenBipartite
import FifteenEighty
import FifteenMixed0
import FifteenMixed2
import FifteenMixed3
import FifteenOrigin
import FifteenPairings
import FifteenReorder
import FifteenRise
import FifteenRung
import FifteenShort

/-!
星汉计划 · 观测与四色
核心无条件上界在 Xinghan.Reduction.five_color。
一般四色归约在 Xinghan.Reduction.four_iff_five。
两者相差一个颜色，也相差一个仍未完成的存在性证明。
固定五圈的推进见 Xinghan.Fixed.fixed_boundary_permutation、aligned_every 与 count_obstruction。
五步产生同一边界的另一份内部实现，仍未推出同时复用两次。
第三次推演见 Xinghan.Corona.loop_with_exits。固定操作会无限改道，换操作可在三步内离开此例。
通用判据见 Xinghan.Fixed.diagonal_iff、switch_sieve_product 和 Xinghan.Surgery.two_site_step。
第四次推演见 Xinghan.LockedFiber.coverage_counts。单步阻挡可以盖住每份同边界实现。
精确分层、真实可达性、联合检验与半数界分别见 Xinghan.BitFiber.decompose、
actual_iff_readings、gap_surgery、pivotal_move 与 Xinghan.Fixed.lane_weight。
第五次推演见 Xinghan.Twin.minimal_signal、q_core 与 joint_obstruction。
旧检验的两块等重反例见 NoSpectrum。十步三角面障碍见 Xinghan.Ten.no_ten_bc 与 integer_lift。
第六次推演见 Xinghan.Joint.Setup.full_obstruction、opposite_if_bad 与 core_wins。
两个截面之间的联合保向条件有精确容斥公式，是否总能排除负闭路仍未解决。
第七次推演见 Xinghan.Joint.Setup.paired_loops、square_orbit、anchor_exit 与 square_frozen_exit。
四位取等时两条反号的影响可在同一二位面连续实现。抽象限制见 Xinghan.CoherentModel.freeze_one_fails。
一般情形仍未证明存在相容标定或共同保向起点。
第八次推演见 Xinghan.Joint.Setup.short_no_minus25、long_pair、short_zero 与 short_double。
全表受阻时，只要一方对边表不足六条，就可排除交叉积 −25。
若另有邻点沿三角面连通的证书，短表净量逐行归零，长表单独承担绕数二。
尚未处理一般长表，也没有从任意平面图推出这里所用的全部假设。
第九次推演见 Xinghan.Joint.Setup.ring6_zero、six_zero、six_local_exit 与 eight_sum。
邻点沿三角面连通且本位翻动前后均受阻时，至多六条对边的表净量为零。
同侧表任意长度逐行消去见 synced_zero。异侧表的有向计数与共同入口见 flow_net、flow_bypass。
任意表的分量净量都被十整除，见 net_ten。三行受阻时交叉积被一百整除，见 cross_hundred。
只需原起点和一份相邻起点受阻即可排除 −25，见 exclude_minus25。总绕数约束见 half_sum、long_or_exit。
仍未消去一般异侧长表与混合表，也没有一般四色证明。
第十次推演见 Xinghan.Joint.Setup.integer_balance、inner_ten_cycle、road_pair 和 oct_pair。
任意长度的外项与内项有精确整数分解。非零内项强迫两类面交界上有至少十个不同顶点的圈。
外项非零时两份起点的每一对 BD 阻挡路都被迫穿过本分量的两类点。总绕数给出 boundary_alternative。
满足局部证书时的出口与双重复用见 roads_exit、roads_double。尚未一般排除奇数倍双绕数。
第十一次推演见 Xinghan.Joint.Setup.eight_direction、silence_zero、eight_double、inner_five。
固定非 BC 位后，至多八项的表只在一种初始方向上可能非零，要求所比较的起点及各自单翻邻居受阻。
逐位避开这种方向可同时消去短表。若全部表至多八项，得到双重复用。
任意非零内项在本位十步翻向时强迫第五时刻的 BD 路共用五个指定点。
剩余长表的双方向必要条件、循环与条件性出口见 both_directions、long_cycle 和 sign_double。
尚未证明每份受阻记录内外同奇偶，也没有一般四色证明。
第十二次推演见 Xinghan.Joint.Setup.ordered_stable、inner_rigid、extra_crossings、six_common。
同一条交界圈上选出的两组上穿，在半程 BD 路上各自连续。相反初值下，至少一次跨记录的
AC 与 BD 路相交落在五点之外。若十步输出也固定非 BC 位，可提取两组三点共六个公共必经点。
全部起点受阻时，两种初值都能给出非零净量需要至少十二项，见 pair_twelve。
所有表不足十二项时有 ten_double。更长表的必要条件与条件性出口见 paired_long、
short_joint、protected_direction 和 paths_double。尚未排除一般长表的双向障碍。
第十三次推演见 Xinghan.Joint.Setup.twelve_excluded、pair_sixteen、fourteen_double。
同一面扇中传播两份起点的读数，十二项和十四项都不能双向非零。加三角形填充时，
specific_defect 给出修正不等式严格的位置，solve_short 同时消去不足十八项的表。
在反设下，inner_forced_zero 用两次等分排除所有长度的翻向内项，不需要填充。
有填充时，paired_eighteen、both_blocks_long 分别给出共同切片及两个块的长表条件。
检查局部出口见 mixed_double、ordered_double。
本轮最后的 two_masks_double 不再限制表长，也不需要邻点连通。对同一五边界的
两个第一位块，view_triangle 和 flat_index 在每张三角面上抵消，sector_rim 在
外圈给出 2。有向三角面足以推出双重复用。反过来，three_masks 去掉了块数假设，
指出无出口时固定边界的实现至少给出三张第一位图样。
更一般地，Panel.pair_double 只需要两个指定块之间有双向的单点取色覆盖。
无双重复用则任意两块合计至多占全体的四分之三，见 Panel.quarter_out。
等号时大块的一个自由位决定去向或来向。若恰好三块，Trio.one_direction
给出一大两小的比例与共用一位的两条分支。
第十三次补充见 Panel.same_lock、Panel.quarter_both 和 Trio.both_directions。
同一位同时决定去向和来向，十步动作由侧别和颜色组决定。Trio.ten_motion
把这一结论同十时刻整数环绕合用，Panel.large_pinned 给出大块的横向约束。
若控制位是 BC，Trio.two_roots 迫使同一自由分量上出现两个异色交点。
Panel.ended_trace 恢复交点及其对边的十时刻记录。两个小块的有向计数
若共用一张面，只能异号相消。Panel.four_occurrences 给出四次净正贡献。
不预设双重复用失败时，Panel.reverse_cap 给出反方向两端各自缺失的取值。
Setup.first_quarter 和 Setup.five_signal 在至多两块时，保证至少四分之一的
起点能在前五次检查中找到出口。若恰取等，Panel.quarter_sharp 给出两块
等重和一位决定的分支，出口块的带符号容斥系数恰有两个非零频率。
进一步由 Panel.no_domination 和 Setup.surface_third 将全表的下界改进至三分之一。
故总数取四分之一的分支已排除，见 Panel.quarter_never。等大两块的总比例至少一半，
若总比例为三分之一，Panel.two_rates 要求二比一与同一位控制来向和去向。
回到十二项疑问，Setup.two_of_four 只用两行与有向三角面。若两行在目标位
都翻向，四个余位下双方净量皆零。每个指定方向至少有两处在原始和修正表上
同时非正，见 loss_reading。绝对值问题另见 four_alternative 和 port_unit。
Setup.local_same 与 local_sixteen 分别给出三行、四行的长度障碍。
再加三角形生成闭路，Setup.sixteen_dichotomy 从十六项双非零推出两份
五步出口。内项用相邻 AD 单翻，外项用整分量拼接。Setup.choose_local 通过
严格增加的可达点数同时选向。剩余问题见 odd_remainder、odd_below_twentyfour。
精确计数见 Setup.exact_four，四个原校正项的绝对值为一，符号两正两负。
Setup.erased_each_sign 证明每个可消去的端点集合严格损失等量正负项。
Setup.union_budget 同时处理两行入口。Setup.twelve_everywhere 只用两行，
在双非零的十二项表中每处都要两行同时不同侧。再加邻点沿面连通，
Setup.two_families 给出两族前五次检查内的出口。
原始零项见 Setup.raw_law、raw_rest_four。未扣势差的零项与绝对值四项
的两个有向数差各为两倍内项且彼此反号。Setup.cross_total 分辨对方入口
与净量，Setup.fixed_ends 将两份非零净量定位到同一分量中的相反两端。
Setup.height_one_bit、end_paths、central_edge 给出六层、五道整数截流和
每条路上一条共用的中央边。Setup.span_slice、long_span_slice 保留一个
所有位都须跨过六层的子切片，Setup.slice_from_paths 给出混合长度条件。
三块情形的 BC 控制位另有接触面数下界，见 Trio.three_stars、StarRun.loss。
面数十二时仅有两点在面表中出现，各有六次 AD 入边。再加邻点沿面连通，
该分量恰为一条边，见 StarRun.single_edge。三块下的一个充分条件见
Trio.thin_double。这里的面表与原来十二项的对边表不同。
等号时两端各有六个不同的外邻点，见 StarRun.two_fans。StarRun.forced_pair
证明每批可固定两个分属不同 AC 根区的 A 邻点，所有 BD 路经过本批的 B 端。
只翻这个位，公共 A 邻点换根，两行的 AC 接根路都经过当行的 C 端。
反向五圈的跨组分量也必须接根，见 Panel.prior_pinned。StarRun.paired_roots
同时约束公共 A、D 两点。第七时刻回到实际前驱读取，见 StarRun.sevenAcross。
两个三格次序都受平面性限制。StarRun.not_twelve 结合模六余数排除等号。
再由 Panel.star_even 推出三块 BC 分支的接触面至少十四次，见 Trio.three_fourteen。
Trio.short_double 不再要求预先排除两个六邻点的单边分量。
对 AD 控制位，另有同一个自由 BC 分量隔开它和五圈。把同一张有向表
任意拆成简单圈，两个分支各有圈长至少十，见 AdRun.joint_wall 与
Trio.three_tracked。利用两类下界的充分条件见 Trio.small_double。
给内外两面同时按起点极性计数，任一极性的净量都是一，见 AdRun.inside_total。
内侧 A、D 过渡的第三点都在同一个小块自由 BC 分量上，见 AdRun.one_middle。
两种极性迫使两端异点，重叠区无法连通，见 AdRun.paired_gaps、Trio.three_split。
Trio.three_clock 给出一个固定的自由 BC 位，每份大块实现经过十步都翻向。
按五步为一轮，任一完整回返轮数是四的倍数，四个相位等重，见 Panel.clock_parts。
在 AD 分支，排除两次控制读数不同。每个小块在同一自由 BC 位上逐行翻向，连接两处内表点的有支撑路径在五道切口上有相同奇数净量。
任意分组数下，连续三段若按 P、Q、P、Q 读出，十五步内必有一次出口，见 Panel.fifteen_exit。
只展开三对局部命题的 35、49、45 个合取组合，由 Lean 验证一张任意三角形上的零和。
十步受阻且返回原分组的起点数 H 与首段有出口的起点数 E 满足 2H + E ≤ N，见 Panel.ten_bound。
AdRun.impossible 排除 AD 控制位。三块反设下由 BC 位控制，两个小块隔轮交替，见 Trio.three_BC。
Trio.half_ten 证明 H 恰为总数的一半。只对外侧 BC 位施加接触面上界的充分条件见 Trio.bc_double。
Crossing.cross_bound 在禁子式平面性和三角形积分条件下证明任意二分的跨组边至多 2n−4 条。
删去中心的五圈图取 AD 与 BC 两组时上界为 2n−5。Panel.half_forest 与 Trio.three_forests
证明占全表一半的块在无双重复用时逐行取等，删去任意一条跨组边都会破坏接根。
Panel.bit_balance 与 Panel.mixed_zero 分别给出单翻的边数差与双翻的整数容斥等式。
Panel.fork_through 证明外邻点间的替代路必经另一侧。若一份实现只交换一条边两端的
B、C，Panel.three_matchings 与 Panel.last_matching 给出四套配对。Panel.split_exact
在 B 端同时触及两个 AC 根区时证明有且只有一对不能在删去两端的原图中相通。
单边的外邻点沿共首尾的任意长简单点列逐位配对。第一帧和第七帧的同读例外各至多一个，
按各自的行号传递，见 StarRun.Sole.first_once、last_once 与 line_law。
单边控制分量的外邻边只要净次数非零，就能在两侧构造共首尾的简单点列。固定初色时，
两端各自的时间标记取反，面表净次数逐边反号，见 StarRun.Sole.flux_transfer 和 count_iff。
在相同条件下，将总环量二集中到一端的邻边表，必有双时刻同读且净次数非零的邻边。
另一端传回的逐值符号关系排除了这条边，故单边控制不可能，见 StarRun.Sole.impossible。
Trio.three_extended 证明三块反设下 BC 控制分量至少有三个点，两个方向的接触点都有十时刻记录。
不要求邻点沿面连通，也不设接触面数上限。相应双重复用充分条件见 Trio.small_BC_double。
任意大小的外侧 BC 分量，给定外部二分的每一对连通块，所有中心的对边净量之和为零。
Panel.other_flux 将单中心的实际净次数等同于其余中心合计的相反数。Panel.get_counter 找到反号实边。
若分量删任一点后仍连通，则在每份实现的每种二分下，回应位置唯一且整数逐值反号，见 Panel.exact_counter。
若有两个不同回应中心，其中一点会截断另两点之间的分量内路径，见 Panel.distinct_counters。
取同一张最短面表，允许任意割点，每个非零外邻边在固定分组下都有唯一的非零反号回应。
Core.positive_face 证明最短表每张实际面恰有一个正向净单位。跨分组若改配，至少涉及四条不同对边。
遇到内外 BC 邻点的同色交接点各至多两个时，两种分组与单翻前后同步，见 Panel.mates.four_layers。
一行中两色交接点各至多两个就足以让所有行、所有分组的搭档相同，见 Panel.mates.all_rows。
Panel.cross_on_table 给出可见端点间跨组实边的出现性。Panel.jump.visible 将交接点限制在同一张最短表内。
对最短面表内实际出现的边，Panel.support_links 证明顶点周围的面相连。改配要求每行至少三处 A 和三处 D 端点。
若正反抵消后余边或端点至多六个，发生改配便迫使一个六圈和全部行共享的二选一关系，见 Panel.moves.switched。
Panel.innerWay.barrier 证明一份实现中的纯内段能排除所有行的外部连接。
最短面表的邻点连接、表内外路径替换、着色延拓、任意轮的十时刻记录相同。
最小反例不会遗漏支撑点。表内至多三名控制点时，六条余边上的搭档固定。
剥面推出可见部分的整数三角形生成。最小反例只需五圈面表。
可见部分至多两张分组图时已有双重复用，三块反设每张最短表都有原控制位的三点与十四面。
环流在指定面表上逐面分解。任意标记的对边出现次数在最短表达到最小。
在临界图上若每个非分离无弦圈为三角形，可以直接构造五轮和面表。
已在有限支撑的禁子式表述中证明非分离圈补弦的条件和五轮几何归约。
Completion.four_iff_exit 将一般目标归到同一张最短表、五个起读位置均有三种内部分组的场景。
Windows.incompatible 排除相隔四步的 D 集复原与分组复原。Overlaps.at_most_one 限制每三个连续十步窗口。
Neighbor.four_iff_rich 把一般目标等价归约到连续三席各有四种真实分组的同表五轮出口。
Translate.spacing 给出六个起点内十步分组回返的间距。MassClock.growth 给出相隔三步的严格增大。
GateClock.single_half 排除两处半数块，FourSeats.four_iff_wide 将一般目标归到连续四席的出口命题。
第十四次从局部标架与面符号出发。SignField.four_iff_sign 把一般目标等价归到两个相邻零点。
Crease.exact_reading 证明撤去整体正负后，面符号恰好保留所有同色关系。
Clusters.three 给出三簇判据。TripleField.joint_point 说明没有出口时任取异席三场必有同一内点的四类面。
Winding.four_iff_winding 与 Cubic.cubic_exit 把相邻两零归到一个标量的三阶表达。
Pieces.start 和 Pieces.retry 从两份异席读数切出互补面集。Axis.all_linked 给出没有出口时的方向连通性。
CutPath.integrate 将穿面路径积分回原顶点，Area.exact_net 给出两倍面积为负二的整数等式。
RootAxis.root_diamond 把交会缩到两个真实根，RootStrip.exact_range 说明每条跨根实边都不可绕开。
Directed.locked_path 在两个指定根区的跨边上建立一条从第二席到第四席的有向路。
StripFlow.through 给出两侧第三点分属不同根区的有向路。PairMeter.joint 在同一条实边上测两对相邻分量。
FourRoots.table 给出每对 AB、CD 分量的带符号总量。FourRoots.four_roots 找到四个指定根共同见证的一对三角面。
Relative.all_choices 与 Repaint.independent、exhaust 把固定第一位的全部重填写成各对相邻簇的独立相对选择。
SilentCut.criterion 把同块解除 BD 阻挡等价为一条不含冲突的割。
ExchangeDisk.order_of_choices 在一张九点图上分开每次有路与同一条路始终可用。
把一位补全化成每面两值与每内簇奇度点为偶数。一般四色等价于加上五圈恰有一个亮点。沿旧着色的边流可检验任意一批翻动。
模四面和的两个相邻输入等价于一般四色。证明区域不等式、可搭配的圈边、固定逐面和时的两条共同迹与顶点冻结，并用九点图说明不同面和的区别。
精确刻画相邻面的交换，分别保持两类同号邻接数，并给出所有重填共有的绕行。
标记与首位可以逐点逐边精确还原，校准两点后唯一。可只沿异号面连通，按同号面簇检查整数差，删标记时保住原先所有双输入搭配。
三套标记可以同时最少。只准空位报告任意自然数，校准一张三角形后，成败恰由冲突路径判定。另证开口段守恒与奇数轮读法。
从空位平方和得到逐边整数二次式。固定格点和欧氏尺，精确等长与分层读数的容量取决于允许平面及读数条件。
按顶点求和留下带符号的邻接核，按边求和留下两份独立标价。删中心后的五个对角系数给出精确复用余量，等于四比一总权的十二倍。
一批面的核中每一种非零边差都成偶数出现。负项可删去一面而不减核重。五点修正后全表项的每种单删都变轻，直接数四比一则这一项消失。
同一张归约盘上，边界每簇可独立赋值。互补两侧共享五处全同的核向量，相对自由位数之和为零、二或四。中间层有精确的非严格下界，严格性与一般四色等价。
逐角接合给出边界等价类和原核的准确计数。两份报告同步翻区，保证至少三个少数位置能让全部三角形同时出现两种读数。长奇环仍需排除。
在每份固定异同表上证明四项恒等式。把五份报告合成两个坐标，证明不能五步闭合，并把回文面的有向差额精确限制在两坐标都能同号通到外圈之处。
四维嵌入给出六个同时守恒的面积和一个面偶行列式之和。连续六份报告的四个窗口强制两处不共边的回返，四个方向模二独立。
五个真实第三点的方向联合反转，奇阶符号和为零。二点相关的绝对值给出接回边界的实现数下界。
固定五位联合读数的全部实现给出十层整数表。多数时刻集的正负环绕面数相差二，分歧必在第三点以内。
对半事件图的负闭路净时差为十的非零倍数。单点负闭路等价于两色对半严格交替，真实轮转周期恰为四。
交替点的邻点必有分歧，排除三色分歧时层数恰三或至少五。全为三层时，对边在时间五圈上守向计数。任取这一类中心，其面总量都是十五的倍数，外面仍有非零面。
相邻时间缺口限定同一三角面的两种三循环读数。六对颜色同时有路，AC 与 AD 同抵一个外圈 A 根。两种根各占一半，保持分组的双色交换不能互通。
有交替点且恰两份实现时，改动点必须强连通。用三角面的整数权证明互补森林与接回五圈等价。恰有两份且存在交替点时，BC 和 BD 都是森林，各至多一个自由分量。
两种交界读数给出联合容量限制，读数唯一等价于双色森林。恰占半组时，标签沿十层任意相容改道保持，回到起始层必取反。
自由双色分量精确给出交界读数的二次幂重数。两批独立方向能否同用，等价于它们既不共点也不接边。分支总重进一步限制整组。
原点簇的双控制、点簇的完整恢复条件、共边同象限的限制与沿边旋转闭合的充要条件。
同一点的联合命中、象限总量的容斥还原、直线读数上界与共同转角的阻碍。
第十五次把同表五轮场景封成三价网。Marked.four_iff_probe 与 four_iff_binary 给出两种等价目标。
lock_odd 与 optimal_probe 给出转向记录的奇数重数与最高次项的最短读法。top_budget 和 window_bound 限制实际点数。
product_zero 区分环带的常数项。closed_coefficient 与 dodeca_certificate 核验圆盘与拉链模型的系数及十二面体端口。
mixed_certificate 允许成簇平移，recover_ok 逐步回填，cycle_family 给出低价标记的独立偶子图。
fixed_cycle 检验指定拼接，pulse_minimum 与 dodeca_zip 分别核验六位下界和任意指定双边的端口扩张。
together_iff、unique_joint 与 joint_euler 核对同一十二面体的两侧交集。joined_sum 证明两种接口保持求和。
exact_limit 核对固定锚后首个可见点数。panel_threshold、panel_both 与 panel_exclude 核对三十点网上的换向。
all_future 与 same_expanded 核对共同扩张的等价。lost_one_round 核对不丢记录时的三步差。
code_complete、three_for_future 与 transfer_expanded 核对最小记忆及跨图迁移。
Belt.rows_vs_readings、Belt.exact_four、Belt.lights_up 与 Belt.belt_zip 核对任意多圈四方带的四次读数、同面插入和整图相容性。
Forecast.predict、Forecast.tested_ok 与 Forecast.certify 核对面坐标的完整性及逐边预报。
Contact.vertex_exact、Contact.edge_exact、Contact.need_eleven 与 Contact.need_four 分开接合可辨性与最少编码。
Contact.fixed_lower、Contact.adaptive_lower 与 Contact.adaptive_upper 核对预排八问和自适应五问。
Contact.same_space、Contact.all_reached 与 Contact.no_separate_edge 核对四层线性空间及逐边检测的限制。
Contact.Span 的 invisible_change、certificate、retrieve 分离单处接合、固定非零证书和远距离读数。
three_sufficient、three_necessary、cover_iff 和 all_rows 验证任意多段上的三列还原边色与二元矩阵四秩。
exact_time、fixed_time 和 replace_all 分别核对整张表的问数和逐项代点。
Contact.Span.Echo 的 pick_pair、reduction_all 与 paint_ok 核对对角值、二段比较和逐边还原。
physical_time、physical_fixed、quiet_time、quiet_fixed 核对改变核心标定前后的精确问数。
Wheel.all_sizes、Wheel.complete 与 Wheel.formula 核对任意长棱柱的真实地址选点、全部读数和准确计数。
Cut.key_complete、Cut.fixed_width、Cut.three_bits 与 Cut.nine_bits 区分确定的片段、已知点数和形式异或。
Cut.real_quota、Cut.real_swap 与 Cut.real_both 把列内换位、整列调序及其组合的充要条件接到实边图上。
Twig.tree_exists、Twig.possible、Twig.criterion 和 Twig.expanded_live 核对最大度三的简单圆盘图、选点和三价端口。
Pivot.exact_rank、Pivot.control_no、Pivot.control_yes、Pivot.test_iff 和 Pivot.graph_setup 核对留空表与二元消元。
Exchange.forecast、Exchange.shortest 核对一次换位的预报和任意二元交替表的最短分解。
Exchange.Sixteen 的 no_order、shared 与 indistinguishable 核对同图异序、共同亮点与不可预报的一格。
Compass 的 enough、feasible、common_laps 与 same_site 识别标定等价、相容性和多轮共用约束。
Compass 的 full_range、two_actual、cannot_win 与 no_decision 在同一张网的固定三处检验问数。
Compass 的 approved、closed_shift 与 minimum_area 核对验收条件、平移与整坐标面积方案。
Moving 的 two_controls、by_tapes 与 no_direction 分别核对时序拼接、覆盖和失去方向后的剩余读数。
Moving 的 shaped、network、dots_from_odd 与 tapes_iff 接回无交叉判断、三角覆盖与环带标记。
Meeting 的 with_atlas、criterion_ask、same 与 surgery 连接几何象限、偏移分类与改动一处的判断。
Latitude 的 all_programs、fifth、proper 与 marked 验证奇数纬线族的最省修复、回返与环带标记。
Latitude.exact、together 连接从北到南的积分与同一圈的传播。Needle 的去色输入从 single 推到 from_dimensions。
Recall 的 unlimited、known、memory、archive 分别证明无时钟、已知时长、盲退、指定存档点所需状态数。
Recall.exact_time、exact_count 与 scan_on_graph 区分两个候选的最短期限和查明任意过去的最少问数。
Recall.chart、local_memory、exact_room 核对固定同一张图上的完整标记、有限可见的最少名字与剩余层数门槛。
Selector.threshold、under_forever 与 same_globe 验证二值筛选何时足够、何时所有未来都无法补回遗失的区别。
Selector.recovers、optimal_bits 与 exact_lamp 核对逐步补记的代价和最早可能相反的亮灯时刻。
Ribbon.criterion、optimal 与 solve 在多环上核对匹配汇总的净量判据、最少的非中心点边与实际构造。
Ribbon.parity、bridge 把全部匹配异或还原成单次形变读数，并标出仍待证明的条件。
Mirror.closed、all_seventeen、minimum 与 nine_min 给出移动原点的漏点判据、最少十七种作用及自适应五问和固定九问的下界。
Mirror.forward_formula、window、preserve_all 与 solves_exactly 允许任意匹配、共享虚线和奇环，只在偶环各预放一点就保留非零存在性。
Mirror.joint 证明任意后续能自由选择时，十七种作用各测一次，最少共问七十二次。
Branch.preserve、future、width_bound 验证同一批前缀标记对所有后续线性问题都保留最低费用。
Branch.agrees、optimal、all_zero 与 fast_iff 从星表直接构造全局最少圆点的非零方案或判定所有读数为零。
Diamond.replace、port_value、criterion 把菱形段的两个方向分开。非零恰好同时满足每段有向和及全局整除。
Diamond.exact_minimum、recover、complete、unique_code 给出任意正段数的最少点数与全部非零点表的无重编码。
Triple.formula、glue、existence 验证三线切口的精确外部读数、复合方式与非零性分解。
Triple.report_spec、two_enough、cutSolve、solves 与 verified 每边只传一至两份最低费用原始点表，拼接得到全局最优或判定全灭。
Listen.sealed_iff、threshold 证明通用三线读出，Listen.only_outside、open_inside、short_iff 给出立方体切口的 10 类和 243 类精确记忆。
Listen.double_minimum 对同一旧表的独立副本，证明所有预定亮灭提问中 24 问、54 个新增点同时最少。
Listen.Hear.optimum 对同一立方体，允许根据回答选择下一份加点表时，构造最坏十二问的树并用两题的交叠证明下界。
Listen.Hear.both 复用已知回答，给出树高十二、最坏新增点数二十四的实际方案。
Listen.Hear.Fee.optimum_real 进一步证明十二问内最坏至少要加二十四点。两个下界都落在真实输入上。
Listen.Hear.Trade.exchange 则构造十三问、至多二十三点的真实方案。在二十三点限制下，最坏问数为十三且最少。
Listen.Hear.Faces 在余二的 81 份记忆上用六个面还原单点题全部读数。证明每份非常值面表都能实现，给出各自重数。任一组单点题保证见亮、恢复整张单点答卷、连通六面三者等价。即使逐题选择，最坏也要五问才见亮。
Listen.Hear.Floor 在同一张立方体的可重复试验里证明，不限提问次数时，辨认旧记忆的最坏新增点数恰为 23。两项最坏预算同时可达，当且仅当至少容纳十二问二十四点或十三问二十三点。
Listen.Hear.Task 在八种明确的立方体实验上证明四种预算判词的充要条件。十二问二十三点一次即可分出全部四类预算响应，预算相同不保证做法可通用。题意清单中若有两种判词则返回一对实际分歧。
Listen.Hear.Mean 分开见亮、恢复单点答卷与同时完成两者。对第 2 组所有 81 份记忆各提问一次完整流程，最少总问数为 143、399 与 405。三种结果都由明确提问树达到。
Listen.Hear.Prior 对立方体第 2 组任意自然数频数给出三种最优性准则。只有 137、140、143 号不能提前交卷。见亮的最优值总能由一个五问次序和一份逐步下界共同见证。
匿名轮次一见亮就停。整数或奇数模数大于一时恰需八轮，正偶数模数下恰需九轮。以 81 份各一次计价，完整轮表的最少问数分别为 1144 与 1293。前八轮的奇偶读数恰好遗失一个共同位。见 CensusTwins 及 CensusPrices。
允许匿名记录中途换卷 n 次。要保证静态解释曾在一个非空段真实出现，整数恰需 7(n+1)+1 轮，奇偶恰需 8(n+1)+1 轮，标准问价也精确达到。只看最后一轮仍不能保证当前解释。见 WindowAnswer 及 WindowOptimum。
Census.Turn.fixed_loss、minimax、real_lower 与 real_upper 给出一人换卷时固定问序和随机轮表的最小最坏额外费用。many_minimax 允许多份基准和多人换卷。
Census.Turn.necessary_form 证明在五问清单中达到最优反过来迫使前四问等同于同一坐标架族。least_orientations 与 odd_eighteen 检验镜像奇偶。
Census.Turn.number、frame_limit、one_extra 和 blind_if 核对观察剩下的全部余数解释，以及代价最优带来的永久盲区。
Census.Turn.dual_control 和 universal 同时实现两种保证，前者给出禁用镜像时的精确最小轮数，后者的下界对任意有效五问清单都成立。
Ports.exact_two 与 minimum 给出非空连通三价网在三值线性观测中的最少转向数。两岸图为 n/2，其余为 n/2−1。
Ports.tune_all、trial_back、dual_control 和 cover_iff 将所有未选位置的限制放回同一张图，精确说明剩下的覆盖问题。
Ports.two_budgets 与 binary_budget 给出标记点数上界。两岸图无条件成功，一般图仍须证明至少一组符号不被覆盖。
Ports.selection_ok、play_eq、query_match 和 run_eq 核对缓存与按需读取。
独立的 coord_action、seven_needed 与 short_minimum 核对八元数基元左乘历史的精确位数和最短重写。
尚未排除三块中的 BC 控制分支及更多分组，一般四色证明未完成。
-/
