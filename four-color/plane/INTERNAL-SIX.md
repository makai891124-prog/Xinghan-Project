# 从任意五点分隔集到安全收缩

[目录](README.md) · [相邻两次收缩](TWO-ARCS.md) · [五点圈两侧的共同读数](PENTAGON-SEAM.md) · [邻圈和补边](CORNERS.md) · [从度数出发](LIGHT-RINGS.md)

接着研究补边到极大的假想最小反例。这里的「分隔集」指删去这些点及其边后，剩余顶点可以分为两组，两组都非空，互相没有边。「极小」指没有任何真子集仍能分隔。两组之间可以有许多条路经过分隔集，也可以有若干小块，定义没有假定每组连通。

## 1. 为什么至少要五点

设 K 是一个极小分隔集。任取其中一点 x，沿 x 的完整邻圈走一周。两边都要看见。若看不见一边，删去 K 中除 x 以外的点就够了。邻圈中从这边走向那边再回到这边，两个方向都得经过 K 中的点，且经过的是不同的点。于是每个 x 在 K 内至少有两个邻居。[两段弧](RimProbeOpenArc.lean)、[越过分隔点](RimProbeFenceHits.lean)、[separator_degree](RimProbeFenceDegree.lean)

若 K 只有四点或更少，且其中有三点两两相邻，去掉可能多出的一个点就成了完全图。这种分隔集已由 [no_almost_clique](SmallCut.lean) 排除。若没有三角形，取 x 在集合内的两个邻居 a、b。它们都需要第二个邻居，就只能共同选第四个点。这形成无对角线的四边形，与[四边形引理](CORNERS.md)矛盾。空分隔集也由完全图情形排除。[MaximalNet.five_connected](RimProbeFiveConnected.lean)

## 2. 为什么五个点一定围成圈

若有五点分隔集 K，它已经是极小的。每个点在其中至少有两个邻居。再从 K 的两侧各取一个连通分量，分别缩成新点 u、v。每个分量都必须接触 K 的每一点，否则删去它的接触点就足够。第二次收缩要在第一次得到的同一张平面图里做，保持 K 内部原有的边和第一次的接触。见 [extra_gather](RimProbeOtherSide.lean) 和 [both_centres](RimProbeTwoCentres.lean)。

若 K 中的 x 还在 K 里接触了三个点 a、b、c，那么左边 u、v、x，右边 a、b、c，左右之间九条边俱全。删去多余的边就得到不能平面画出的完全二部图 K₃,₃。该结论由[无三角形的平面边数上界](ThreeEach.lean)推出。所以 K 内每点也至多有两个邻居。[separator_no_three](RimProbeTwoCentres.lean)

五个点各有两个邻居，就得围成一圈。若分成两个圈，每个至少三点。Lean 先排除三角形，再给出一圈的具体次序，见 [SmallCut.no_triangle](RimProbeCutTriangle.lean)、[SmallCut.chain](RimProbeCutChain.lean)、[MaximalNet.fence_five](RimProbeCutCycle.lean)。

## 3. 为什么分开的一侧只有一个点

由[两边着色的拼接](PENTAGON-SEAM.md)，两边不能都含至少两个点。于是确有一边只有一点。这个点的邻居全在 K 内，它至少有五个邻居，所以恰好是五度点，邻居集合正好是 K。我们得到了通常称为内部六连通性的分隔结论。[MaximalNet.internal_six 和 small_cut_is_neighbourhood](RimProbeInternalSix.lean)

## 4. 一条边怎样安全收缩

取一条边 vw，假定它的两端**没有共同的五度邻居**。把 v 并到 w，去掉自环并将重边视为一条边。假如小图能被至多四点分开，把这些点和分开的两边都取回原图。

- 若分隔集不含合并点，原图仍只需删去至多四点，矛盾。
- 若分隔集含合并点，取回后多出一个点，共至多五点，且 v、w 都在其中。由上一步，原图必有一个五度点同时与 v、w 相邻，矛盾。

上述结论的形式化是 [cut_pull 和 pull_fused](RimProbeCutLift.lean)、[MaximalNet.safe_contraction](RimProbeSafeShrink.lean)。这里「安全」只保证收缩后仍没有至多四点的分隔集。较小图能着色依靠最小性。怎样让小图着色允许我们重新拆开 v、w，需要另外的论证。

这条路线复现了四色研究的经典结构限制，未调用已有四色定理。能否排除余下的最小反例，仍取决于怎样找到能还原的局部或全局结构。
