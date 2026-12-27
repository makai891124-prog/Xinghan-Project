import ThirteenCrossMixed

/-! 删去一个共同邻点时，同色的两端不可能在原来那一层仍有路。 -/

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
variable {k m : Color} {a₀ : V}
theorem rooted.join (a : rooted G A s [x]) (ma : a₀ ∈ s) (mb : b ∈ s)
    (u : A a₀) (v : A b) : Walk G.edge A a₀ b := by
  obtain ⟨y,t,p⟩ := a a₀ ma u
  obtain ⟨z,t',q⟩ := a b mb v
  rw [List.eq_of_mem_singleton t] at p
  rw [List.eq_of_mem_singleton t'] at q
  exact (reverse_walk p).append q

theorem avoid_map {F : V → Prop} (p : Walk G.edge F a b) (off : ∀ i, F i → i ≠ x)
    (sub : ∀ i, F i → A i) : Walk (skip G x y).edge A a b := by
  induction p with
  | start e => exact .start (sub _ e)
  | step u e t ih =>
    exact ih.step (.inl ⟨undirect e,fun m => off _ u.ends m.1,fun m => off _ t m.2⟩) (sub _ t)

theorem noBypass.fork (t : noBypass G d₁) (e : G.edge x a) (f : G.edge x b) (ab : a ≠ b)
    (xa : d₁ x = k) (ca : d₁ a = m) (cb : d₁ b = m) (cross : k.1 ≠ m.1)
    {F : V → Prop} (p : Walk G.edge F a b) (off : ∀ i, F i → i ≠ x)
    (sub : ∀ i, F i → Two d₁ k m i) : False := by
  have d : mask d₁ x ≠ mask d₁ a := by rwa [mask,mask,xa,ca]
  apply t _ _ e d
  rw [xa,ca]
  have h : (skip G x a).edge x b :=
    ⟨f,fun u => ab u.2.symm,fun u => G.irr _ (u.2 ▸ f : G.edge x x)⟩
  have q := avoid_map (y := a) p off sub
  exact Walk.append ((Walk.start (ok := Two d₁ k m) (.inl xa)).step (.inl h) (.inr cb))
    (reverse_walk q)

end Xinghan.Joint.Crossing
