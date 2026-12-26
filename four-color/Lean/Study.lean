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

/-!
星汉计划 · 观测与四色
核心无条件上界在 Xinghan.Reduction.five_color。
一般四色归约在 Xinghan.Reduction.four_iff_five。
两者相差一个颜色，也相差一个仍未完成的存在性证明。
固定五圈的推进见 Xinghan.Fixed.fixed_boundary_permutation、aligned_every 与 count_obstruction。
五步产生同一边界的另一份内部实现，仍未推出同时复用两次。
第三次推演见 Xinghan.Corona.loop_with_exits。固定操作会无限改道，换操作可在三步内离开此例。
通用判据见 Xinghan.Fixed.diagonal_iff、switch_sieve_product 和 Xinghan.Surgery.two_site_step。
-/
