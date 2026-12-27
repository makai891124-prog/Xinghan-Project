import ThirteenStarUnique

/-! 两个有向批次各有且只有一个出现过的控制点。邻点沿面连通时覆盖整个自由分量。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


variable (t : StarRun P Q R j p₀ q₀)

theorem Panel.on_path (P : Panel G v x l f c) (p : P.onBit j u) (q : P.onBit j z) :
    Reach (cut G v).edge c u z := by
  have a := mem_of_tag p
  have b := mem_of_tag q
  obtain ⟨_,_,m⟩ := j.property
  rw [m] at a b
  exact (Reduction.reverse_walk a).append b

theorem seen_neighbor (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (a : Seen fs u) (e : (cut G v).edge u z) :
    ∃ w, CyclicFace fs z u w ∨ CyclicFace fs z w u := by
  obtain ⟨b,d,m⟩ := a
  obtain ⟨ub,bd,du⟩ := edges_of_cyclic surf m
  have other : ∃ w, (cut G v).edge u w ∧ ¬ w = z := by
    by_cases k : b = z
    · subst z
      exact ⟨_,(cut G v).symm du,fun h => (cut G v).irr _ (h ▸ bd)⟩
    exact ⟨_,ub,k⟩
  obtain ⟨i,w,rfl,_,h⟩ := links u (fun a => a = z) ⟨z,e,rfl⟩ other
  exact ⟨_,h⟩

theorem seen_along (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (m : Seen fs u)
    (p : Reach (cut G v).edge c u z) : Seen fs z := by
  induction p with
  | start => exact m
  | step _ e _ ih =>
    have g := e.elim (fun h => h.1) (fun h => (cut G v).symm h.1)
    obtain ⟨w,k|k⟩ := seen_neighbor surf links ih g <;> exact ⟨_,_,k⟩

include t in
theorem StarRun.seen_control (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (len : (P.star j fs).length = 12)
    (on : P.onBit j u) : Seen fs u := by
  obtain ⟨z,m,q⟩ := t.find_blue surf len
  exact seen_along surf links m (P.on_path q.1 on)

theorem Panel.two_adjacent (P : Panel G v x l f c) (p : P.onBit j u)
    (q : P.onBit j z) (ne : u ≠ z) (only : ∀ y, P.onBit j y → y = u ∨ y = z) :
    (cut G v).edge u z := by
  have h := P.on_path p q
  have f {y} (r : Reach (cut G v).edge c u y) : P.onBit j y := (tag_eq _ r).symm.trans p
  have k {y} (r : Reach (cut G v).edge c u y) : y = u ∨ (cut G v).edge u z := by
    induction r with
    | start => exact .inl rfl
    | @step a b r e y ih =>
      rcases ih with eq₁|done
      · subst a
        have ab : (cut G v).edge u b := e.elim (fun h => h.1) (fun h => (cut G v).symm h.1)
        rcases only b (f (r.step e y)) with eq|eq
        · exact .inl eq
        exact .inr (eq ▸ ab)
      exact .inr done
  exact (k h).resolve_left (Ne.symm ne)

def StarRun.site (fs : List (Face V)) (u : V) :=
  t.blue u ∧ Seen fs u ∧ P.degreeAD fs u = 6 ∧
    (Q.frame u).rootD ∧ ∀ η, P.beat (t.ι η) u

theorem StarRun.get_site (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) : ∃ u, t.site fs u := by
  obtain ⟨u,m,k⟩ := t.find_blue surf len
  refine ⟨u,k,m,t.six_here surf len k m,?_⟩
  obtain ⟨z,w,l⟩ := m
  exact ⟨t.root_mark surf len l k,t.all_beats surf len k.1 l k.2⟩

theorem StarRun.two_seen (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) :
    ∃ u z, u ≠ z ∧ t.site fs u ∧ t.flip.site fs z ∧
      ∀ a, Seen fs a ∧ P.onBit j a ↔ a = u ∨ a = z := by
  obtain ⟨u,k⟩ := t.get_site surf len
  obtain ⟨z,h⟩ := t.flip.get_site surf len
  refine ⟨u,z,fun e => t.blue_exclusive k.1 (e.symm ▸ h.1),k,h,?_⟩
  intro a
  constructor
  · rintro ⟨m,y⟩
    exact (t.blue_half y).imp
      (fun p => t.unique_blue surf len p m k.1 k.2.1)
      (fun p => t.flip.unique_blue surf len p m h.1 h.2.1)
  rintro (rfl|rfl)
  · exact ⟨k.2.1,k.1.1⟩
  exact ⟨h.2.1,h.1.1⟩

theorem StarRun.single_edge (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (len : (P.star j fs).length = 12) :
    ∃ u z, u ≠ z ∧ (cut G v).edge u z ∧ t.site fs u ∧ t.flip.site fs z ∧
      ∀ a, P.onBit j a ↔ a = u ∨ a = z := by
  obtain ⟨u,z,ne,k,h,both⟩ := t.two_seen surf len
  have all (a : V) (on : P.onBit j a) := (both a).mp ⟨t.seen_control surf links len on,on⟩
  exact ⟨u,z,ne,P.two_adjacent k.1.1 h.1.1 ne all,k,h,
    fun a => ⟨all a,fun m => ((both _).mpr m).2⟩⟩

end Xinghan.Joint
