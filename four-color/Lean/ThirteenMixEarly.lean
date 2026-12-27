import ThirteenOutsideSize

/-!
# 将两份真实起点沿内外分界交叉拼接

每个自由位只选一次，所有顶点都随整位走。若外项的两种方向只留四个
额外位置，交叉拼接的两行都在前五步给出出口，且保留所有共同的位。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}


theorem Setup.mix_choice (P : Setup G v x l f c) (i : K G v x l c)
    (σ τ : Bits G v x l c) (j : K G v x l c) :
    (P.mix i σ τ j = σ j ∧ P.mix i τ σ j = τ j) ∨
    (P.mix i σ τ j = τ j ∧ P.mix i τ σ j = σ j) := by
  unfold Setup.mix
  split <;> simp

theorem Setup.mix_inside (P : Setup G v x l f c) (mi : i ∈ P.bc)
    (σ τ : Bits G v x l c) : P.mix i σ τ i = τ i := by
  refine ite_eq_right ?_
  rintro ⟨u,ext,h⟩
  exact P.ext_out ext (by simp [Setup.owner,P.bc_member mi ((tag_mem_iff i u).mp h),h])

theorem Setup.mix_fixed (P : Setup G v x l f c)
    (i : K G v x l c) {L : List (K G v x l c)}
    (same : Frozen L ρ σ) (same' : Frozen L ρ τ) :
    Frozen L ρ (P.mix i σ τ) := by
  intro j n
  rcases P.mix_choice i σ τ j with h|h
  · exact h.1.trans (same j n)
  · exact h.1.trans (same' j n)

theorem Setup.swapped_symm (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (h : P.swapped fs σ τ i a b) : P.swapped fs τ σ i b a := by
  obtain ⟨ne,da,db,pa,sb,pb,sa,only⟩ := h
  exact ⟨Ne.symm ne,P.door_of_frozen surface same same' db,P.door_of_frozen surface same same' da,
    pb,sa,pa,sb,fun u d => (only u (P.door_of_frozen surface same' same d)).symm⟩

theorem Setup.mix_reaches (P : Setup G v x l f c)
    (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (h : P.swapped fs σ τ i a b)
    (path : Link (cut G v).edge (P.start τ) (f A) (f C) (x s) z)
    (inside : ¬ P.ext i z) :
    runHit G v x f (P.start (P.mix i σ τ)) 0 z := by
  obtain ⟨_,_,_,pa,_,pb,_,only⟩ := h
  obtain ⟨out,inn⟩ := P.mix_spec i σ τ
  refine P.inner_route ht surface links same same' (P.along_link pb (fun _ _ => rfl))
    (P.along_link pa out) (fun u d => (only u d).symm) ?_ path inside
  intro u n trail
  unfold Two
  rw [inn u n]
  exact trail.ends

theorem Setup.mix_early (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ)) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (h : P.swapped fs σ τ i a b) (nz : P.outerSum fs σ i ≠ 0) :
    ¬ Fixed.Stuck5 G v x f (P.start (P.mix i σ τ)) := by
  obtain ⟨z,d,g,edge,ev⟩ := P.outer_event surface nz
  have act : P.acts σ i z := ⟨d,edge,ev⟩
  obtain ⟨y,my,_⟩ := edge.2.2.2
  have inside := P.act_inside hs hs' h g act
  have ac : Two (P.start τ) (f A) (f C) z := by
    unfold Two
    rw [← P.frozen_ad same same' edge.1]
    exact (P.event_roots hs hs' edge ev).1.ends
  have back := P.dual_root ht (P.finite.2 _ _ edge.2.2.1).1 ac
    (P.action_opposite hs ht same same' diff act)
  have ne : σ i ≠ P.mix i σ τ i := by
    rw [P.mix_inside (P.bc_iff.mpr ⟨y,my⟩)]
    exact diff
  exact fun dead => P.action_five hs dead same (P.mix_fixed i same same') ne act
    (P.mix_reaches ht surface links same same' h back inside)

def Setup.earlyWitness (P : Setup G v x l f c) (σ : Bits G v x l c) :=
  ¬ Fixed.Stuck5 G v x f (P.start σ) ∧ Twin.Witness G v x l f (P.start σ)

theorem Setup.early_wins (P : Setup G v x l f c)
    (h : ¬ Fixed.Stuck5 G v x f (P.start σ)) : P.earlyWitness σ := by
  have ok := valid (pin := lanePin x l) P.proper σ
  exact ⟨h,Twin.first_witness P.wheel P.finite ok.1 (Twin.chart_of_same P.chart ok.2.1) h⟩

end Xinghan.Joint
