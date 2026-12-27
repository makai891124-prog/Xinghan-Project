import ThirteenCrossFork

/-! 若共同邻点在第二份实现中离开原来的颜色对，每条替代路都必须碰到一次新进入的点。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

open Xinghan.Shadow (Seat Ink next raw Chart)
open Xinghan.Shadow.Seat
open Xinghan.Fixed (Wheel Good)
open Xinghan.Kempe (Color Link Two)
open Xinghan.BitFiber (mask)
variable {Y : Seat → V} {f : Ink → Color} {d₁ d₂ : V → Color}

open Xinghan.Shadow.Ink
variable {I J M N : Graph V} {b₀ c₀ : Color}
variable {k m : Color}
def mustMeet (G : Graph V) (d : V → Color) (k m : Color) (A : V → Prop)
    (a b : V) :=
  Link G.edge d k m a b ∧
    ∀ U : V → Prop, Walk G.edge (fun i => U i ∧ Two d k m i) a b → ∃ i, U i ∧ A i

theorem force_meet (sup : Supports G s) (t : noBypass G d₁)
    (e : G.edge x a) (f : G.edge x b) (ab : a ≠ b)
    (xa : d₁ x = k) (ca : d₁ a = m) (cb : d₁ b = m) (cross : k.1 ≠ m.1)
    (eq : mask d₁ = mask d₂) (leave : d₁ x ≠ d₂ x)
    (root : rooted G (Two d₂ k m) s [z])
    (same : ∀ i, d₁ i ≠ d₂ i ↔ A i) (ext : ∀ i, A i → (d₁ i).1 = k.1) :
    mustMeet G d₂ k m (fun i => A i ∧ d₂ i = k) a b := by
  have keep (i) (a : d₁ i = m) : d₂ i = m := by
    have n : ¬A i := fun h => cross ((ext i h).symm.trans (congrArg Prod.fst a))
    have d : d₁ i = d₂ i := Classical.byContradiction fun v => n ((same _).mp v)
    exact d.symm.trans a
  have out (i) (v : A i) : d₂ i ≠ m := by
    have h : (d₁ i).1 = (d₂ i).1 := congrFun eq i
    intro g
    exact cross ((ext _ v).symm.trans (h.trans (congrArg Prod.fst g)))
  refine ⟨root.join (sup.2 _ _ e).2 (sup.2 _ _ f).2 (.inr (keep _ ca)) (.inr (keep _ cb)),?_⟩
  intro U w
  apply Classical.byContradiction
  intro no
  apply t.fork e f ab xa ca cb cross w
  · rintro i ⟨_,u⟩ rfl
    exact u.elim (fun h => leave (xa.trans h.symm)) (out _ ((same _).mp leave))
  rintro i ⟨m,u⟩
  have d : d₁ i = d₂ i := by
    apply Classical.byContradiction
    intro n
    have a := (same _).mp n
    exact no ⟨i,m,a,u.resolve_right (out _ a)⟩
  unfold Two
  rw [d]
  exact u

theorem reverse_two (d : V → Color) (k m : Color) :
    Two d k m = Two d m k :=
  funext fun _ => propext or_comm

theorem anchors.ad_neighbors (r : anchors G s Y f d₁)
    (L : Ink) (u : L = .A ∨ L = .D) :
    rooted G (Two d₁ (f .B) (f L)) s [Y q] := by
  rcases u with rfl|rfl
  · rw [reverse_two]
    exact r.ab
  exact r.bd

end Xinghan.Joint.Crossing
