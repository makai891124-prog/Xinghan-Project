import SharedTape
import SharedOpposite
import SharedHub
import SharedRim
import SharedLinear

/-!
# 同一四边表的必要形状

仅按面表的有向重数定义框架。方向随起点改变时只需循环移动起角，
不能重选顶点。异侧情形由共同第三个 BC 顶点给出的两条约束排除。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport switchCube)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

open Xinghan.Flux (Surface)
variable {fs : List (Ten.Face V)} {L : List (K G v x l c)}
  {j : K G v x l c}

open Xinghan.Ten (Time Stamp stamp Sparse Avoid Pair Clock recent Follows)
variable {y r w : V} {U W X Y Z : Stamp}

variable {a b d e : V}

def Setup.ring (P : Setup G v x l f c) (fs : List (Ten.Face V)) (i : K G v x l c)
    (a b d e : V) : Prop :=
  (fs.flatMap (P.collarAt i)).Perm [(a,b),(b,d),(d,e),(e,a)]

theorem Setup.rotate_ring (R : P.ring fs i a b d e) : P.ring fs i b d e a :=
  R.trans (List.perm_append_comm (l₁ := [(a,b)]) (l₂ := [(b,d),(d,e),(e,a)]))

theorem Setup.ring_edges (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (R : P.ring fs i a b d e) :
    P.collar i a b ∧ P.collar i b d ∧ P.collar i d e ∧ P.collar i e a := by
  have get {u z : V} (m : (u,z) ∈ [(a,b),(b,d),(d,e),(e,a)]) :=
    P.mem_collar surface (R.mem_iff.mpr m)
  exact ⟨get (by simp),get (by simp),get (by simp),get (by simp)⟩

theorem Setup.ring_sum (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e) :
    P.net fs σ i = P.weight σ a b + P.weight σ b d + P.weight σ d e + P.weight σ e a := by
  rw [P.collar_sum h surface,Ten.perm_sum (R.map (fun t => P.weight σ t.1 t.2))]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem Setup.ring_seven (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (nz : P.net fs σ i ≠ 0) (a₀ : stamp (P.history σ a) 0) :
    stamp (P.history σ a) 7 := by
  obtain ⟨ab,bd,de,ea⟩ := P.ring_edges surface R
  have go : P.out σ i ≠ σ i := fun eq => nz (P.net_zero fs eq)
  apply byContradiction
  intro off
  have uv := P.collar_pair h ab
  have vw := P.collar_pair h bd
  have wx := P.collar_pair h de
  have xu := P.collar_pair h ea
  have au := P.collar_avoid h ab
  have av := P.collar_avoid h bd
  have aw := P.collar_avoid h de
  have ax := P.collar_avoid h ea
  have b₇ := (Ten.seven_edge uv au av).resolve_left off
  have e₇ := (Ten.seven_edge xu ax au).resolve_right off
  have d₀ := (Ten.zero_edge vw av aw).resolve_left (uv.1 0 a₀)
  apply nz
  rw [P.ring_sum h surface R]
  exact Ten.opposite_zero (P.collar_clock h ab).sparse (P.collar_clock h bd).sparse
    (P.collar_clock h de).sparse (P.collar_clock h ea).sparse uv vw wx xu au av aw ax a₀ off
    (P.shared_gate h ab go a₀ b₇) (P.shared_gate h (P.collar_symm bd) go d₀ b₇)
    (P.shared_gate h de go d₀ e₇) (P.shared_gate h (P.collar_symm ea) go a₀ e₇)

def Setup.divided (P : Setup G v x l f c) (σ : Bits G v x l c) (a b d e : V) : Prop :=
  stamp (P.history σ a) 0 ∧ stamp (P.history σ a) 7 ∧
  stamp (P.history σ d) 0 ∧ stamp (P.history σ d) 7 ∧
  ((stamp (P.history σ a) 3 ∧ stamp (P.history σ d) 4) ∨
    (stamp (P.history σ a) 4 ∧ stamp (P.history σ d) 3)) ∧
  (¬ stamp (P.history σ b) 3 ∧ ¬ stamp (P.history σ b) 4) ∧
  (¬ stamp (P.history σ e) 3 ∧ ¬ stamp (P.history σ e) 4) ∧
  P.hitFour σ b ≠ P.hitFour σ e

theorem Setup.ring_divided (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (nz : P.net fs σ i ≠ 0) (a₀ : stamp (P.history σ a) 0) :
    P.divided σ a b d e := by
  obtain ⟨ab,bd,de,ea⟩ := P.ring_edges surface R
  have a₇ := P.ring_seven h surface R nz a₀
  have uv := P.collar_pair h ab
  have vw := P.collar_pair h bd
  have wx := P.collar_pair h de
  have xu := P.collar_pair h ea
  have av := P.collar_avoid h bd
  have aw := P.collar_avoid h de
  obtain ⟨d₀,d₇⟩ := Ten.same_side_other uv vw av aw a₀ a₇
  rw [P.ring_sum h surface R] at nz
  obtain ⟨mid,_⟩ := Ten.same_side_split
    (P.collar_clock h ab).sparse (P.collar_clock h bd).sparse
    (P.collar_clock h de).sparse (P.collar_clock h ea).sparse uv vw wx xu
    (P.collar_avoid h ab) av aw (P.collar_avoid h ea) a₀ a₇ nz
  have out (t : Time) (on : stamp (P.history σ a) t ∨ stamp (P.history σ d) t) :
      ¬ stamp (P.history σ b) t ∧ ¬ stamp (P.history σ e) t :=
    on.elim (fun m => ⟨uv.1 t m,(Ten.reverse_pair xu).1 t m⟩)
      (fun m => ⟨(Ten.reverse_pair vw).1 t m,wx.1 t m⟩)
  have n := out 3 (mid.imp And.left And.right)
  have g := out 4 (mid.imp And.right And.left).symm
  refine ⟨a₀,a₇,d₀,d₇,mid,⟨n.1,g.1⟩,⟨n.2,g.2⟩,?_⟩
  rw [P.linear_ring h ab bd de ea a₀ a₇ (mid.imp And.left And.left)
    (mid.imp And.right And.right).symm] at nz
  intro eq
  simp [eq] at nz


theorem Setup.ring_orient (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (sq : P.square fs i) (nz : P.net fs σ i ≠ 0) :
    ∃ a b d e, P.ring fs i a b d e ∧ P.divided σ a b d e := by
  obtain ⟨a,b,d,e,R⟩ := sq
  have r : P.ring fs i a b d e := R
  obtain ⟨ab,bd,_⟩ := P.ring_edges surface r
  rcases Ten.zero_edge (P.collar_pair h ab) (P.collar_avoid h ab) (P.collar_avoid h bd) with m|m
  · exact ⟨a,b,d,e,r,P.ring_divided h surface r nz m⟩
  · exact ⟨b,d,e,a,P.rotate_ring r,P.ring_divided h surface (P.rotate_ring r) nz m⟩

def Setup.capped (P : Setup G v x l f c) (fs : List (Ten.Face V)) (i : K G v x l c) : Prop :=
  ∃ a b d e y, P.ring fs i a b d e ∧ (cut G v).edge a y ∧ (cut G v).edge b y ∧
    (cut G v).edge d y ∧ (cut G v).edge e y

theorem Setup.capped_zero (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (cap : P.capped fs i) :
    P.net fs σ i = 0 := by
  obtain ⟨a,b,d,e,y,R,ay,by',dy,ey⟩ := cap
  obtain ⟨ab,bd,de,ea⟩ := P.ring_edges surface R
  apply byContradiction
  intro ne
  rcases Ten.zero_edge (P.collar_pair h ab) (P.collar_avoid h ab) (P.collar_avoid h bd) with m|m
  · exact ne ((P.ring_sum h surface R).trans
      (P.no_shared_hub h ab bd de ea m (P.ring_seven h surface R ne m) ay by' dy ey))
  · exact ne ((P.ring_sum h surface (P.rotate_ring R)).trans
      (P.no_shared_hub h bd de ea ab m (P.ring_seven h surface (P.rotate_ring R) ne m) by' dy ey ay))

theorem Setup.capped_cross (P : Setup G v x l f c) (h : P.live σ)
    (hi : P.live (toggleAt i σ)) (hj : P.live (toggleAt j σ))
    (surface : Surface (cut G v).edge x fs) (cap : P.capped fs i ∨ P.capped fs j) :
    P.crossNet fs σ i j = 0 := by
  unfold Setup.crossNet
  rcases cap with m|m
  · simp [P.capped_zero h surface m,P.capped_zero hj surface m]
  · simp [P.capped_zero h surface m,P.capped_zero hi surface m]

theorem Setup.singleton_capped (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (sq : P.square fs i)
    (single : ∀ u z, i.val u → i.val z → u = z) : P.capped fs i := by
  obtain ⟨a,b,d,e,R⟩ := sq
  obtain ⟨ab,_,de,_⟩ := P.ring_edges surface (show P.ring fs i a b d e from R)
  obtain ⟨y,oy,ya,by'⟩ := ab.2.2.2
  obtain ⟨z,oz,zd,ez⟩ := de.2.2.2
  have eq := single y z ((tag_mem_iff i _).mp (P.owner_tag oy).2)
    ((tag_mem_iff i _).mp (P.owner_tag oz).2)
  subst z
  exact ⟨a,b,d,e,y,R,(cut G v).symm ya,by',(cut G v).symm zd,ez⟩

/-- 所有分量除一位外均可由公共邻点封口时，总量到不了十。 -/
theorem Setup.capped_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (m : j ∈ P.bc) (sq : P.square fs j)
    (rest : ∀ k ∈ P.bc, k ≠ j → P.capped fs k) (s : Bits G v x l c) : P.exitAt s := by
  apply P.exit_of_dead
  intro h
  have eq : P.bc.map (P.net fs s) = P.bc.map (fun k => if j = k then P.net fs s j else 0) := by
    apply List.map_congr_left
    intro k mk
    by_cases e : j = k
    · subst k; simp
    · rw [ite_eq_right e,P.capped_zero h surface (rest k mk (Ne.symm e))]
  have ten := P.net_sum h surface
  rw [eq,single_sum _ P.bc_nd m] at ten
  have low := P.square_bound h surface sq
  omega


end Xinghan.Joint
