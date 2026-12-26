import SharedParity

/-!
# 输入与输出同时取反迫使 AD 分量固定

在全表受阻假设下，利用十步输出的单射性补入一份新的真实初态。
两条对边在这份初态中都须被时刻 4 的同一根分量命中。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {σ τ : Bits G v x l c} {i : K G v x l c} {fs : List (Ten.Face V)}

/-- 对任一输入位，总能同时避开某一行的输入值和同位输出值。
    把输出列的符号按需颠倒。若不可能，整个相反半表单射到自身，
    而指定行还要向同一半表增加一个像。 -/
theorem Setup.both_reverse (P : Setup G v x l f c) (all : ∀ s, P.live s)
    (σ : Bits G v x l c) (k : K G v x l c) :
    ∃ τ, τ k ≠ σ k ∧ P.out τ k ≠ P.out σ k := by
  let xs := Sieve.restrictTo (Fixed.switchCube P.keys) (fun s => s k ≠ σ k)
  have nd : xs.Nodup := (Fixed.cube_nodup P.key_nd).filter _
  have table (s) : s ∈ xs ↔ s k ≠ σ k := by
    unfold xs
    rw [Clauses.mem_restrict]
    exact ⟨And.right,fun h => ⟨Fixed.cube_total P.key_mem s,h⟩⟩
  let g := fun t => if P.out σ k = σ k then toggleAt k (P.out t) else P.out t
  have inj {s t} (eq : g s = g t) : s = t := by
    apply P.out_inj (all s) (all t)
    unfold g at eq
    split at eq
    · simpa only [toggle_inverse] using congrArg (toggleAt k) eq
    · exact eq
  have in_xs (s) (eq : P.out s k = P.out σ k) : g s ∈ xs := by
    rw [table]
    unfold g
    split
    next h => simp [toggleAt,ReturnOrder.set_at,eq,h]
    next h => exact eq.symm ▸ h
  apply byContradiction
  intro bad
  have into (s) (ms : s ∈ xs) := in_xs s (byContradiction (fun n => bad ⟨s,(table s).mp ms,n⟩))
  obtain ⟨s,ms,eq⟩ := Twin.closed_onto (g := g) nd (Nat.le_refl _) into
    (fun _ _ _ _ eq => inj eq) (in_xs σ rfl)
  exact (table _).mp ms (congrFun (inj eq) k)

/-- 同时颠倒起点和终点的 AD 方向，时刻 7 的 D 归属也必须颠倒。 -/
theorem Setup.reverse_seven (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ab : P.collar i a b) {k : K G v x l c}
    (mark : tag (cut G v).edge (lanePin x l) c a = some k)
    (st : τ k ≠ σ k) (out : P.out τ k ≠ P.out σ k)
    (a0 : stamp (P.history σ a) 0) (a7 : stamp (P.history σ a) 7) :
    ¬ stamp (P.history τ a) 0 ∧ ¬ stamp (P.history τ a) 7 := by
  have off : ¬ stamp (P.history τ a) 0 :=
    fun t => st ((P.bit_eq mark).mp (((P.initial_d ht).mp t).trans ((P.initial_d hs).mp a0).symm))
  refine ⟨off,fun on => ?_⟩
  have same : P.out τ k = τ k ↔ P.out σ k = σ k := by
    rw [Bool.eq_not_of_ne st,Bool.eq_not_of_ne out]; simp
  have test := P.ad_stay ht ab
  rw [← P.out_exact ht,P.bit_eq mark,same,← P.bit_eq mark,P.out_exact hs,
    P.ad_stay hs ab,P.last_hit hs ht (P.finite.2 _ _ ab.2.2.1).1] at test
  by_cases hit : Fixed.runHit G v x f (P.half τ) 4 a
  · exact off ((test.mp (iff_of_true (iff_of_true a0 a7) hit)).mpr hit |>.mpr on)
  · exact hit ((test.mpr (iff_of_false (fun h => off (h.mpr on)) hit)).mp (iff_of_true a0 a7))

theorem Setup.opposite_hit (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ab : P.collar i a b) (bd : P.collar i b d)
    (a0 : ¬ stamp (P.history τ a) 0) (a7 : ¬ stamp (P.history τ a) 7)
    (absent : ¬ stamp (P.history σ b) 3 ∧ ¬ stamp (P.history σ b) 4) :
    P.hitFour σ b = 1 := by
  have pair := P.collar_pair ht ab
  have aa := P.collar_avoid ht ab
  have bb := P.collar_avoid ht bd
  have b0 := (Ten.zero_edge pair aa bb).resolve_left a0
  have b7 := (Ten.seven_edge pair aa bb).resolve_left a7
  have mid : ¬ (stamp (P.history τ b) 3 ∨ stamp (P.history τ b) 4) := by
    rw [P.mid_bit ht bd,← P.half_mask hs ht,← P.mid_bit hs bd]
    exact not_or.mpr absent
  have no := not_or.mp mid
  have sp := (P.collar_clock ht bd).sparse
  have at4 := (P.corner_hit ht bd no.1 no.2).2.mpr
    (iff_of_false (sp 0 b0).2 (fun u => (sp 5 u).2 b7))
  exact ite_eq_left ((P.half_hit ht hs (P.finite.2 _ _ bd.2.2.1).1).mp at4)

/-- 不需要限制 BC 位数，也不需要排除负自环。若全表走满两轮，
    非零四边表的起始 AD 分量必被边界固定。 -/
theorem Setup.full_pin (P : Setup G v x l f c) (all : ∀ s, P.live s)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (div : P.divided σ a b d e) : tag (cut G v).edge (lanePin x l) c a = none := by
  cases mark : tag (cut G v).edge (lanePin x l) c a with
  | none => rfl
  | some k =>
    obtain ⟨τ,st,out⟩ := P.both_reverse all σ k
    obtain ⟨ab,bd,de,ea⟩ := P.ring_edges surface R
    obtain ⟨a0,a7⟩ := P.reverse_seven (all σ) (all τ) ab mark st out div.1 div.2.1
    obtain ⟨ob,oe,ne⟩ := div.2.2.2.2.2
    have hb := P.opposite_hit (all σ) (all τ) ab bd a0 a7 ob
    have he := P.opposite_hit (all σ) (all τ) (P.collar_symm ea) ea a0 a7 oe
    exact (ne (hb.trans he.symm)).elim

end Xinghan.Joint
