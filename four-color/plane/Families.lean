import Reach

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} [Fintype D] {G : Hypermap D} {b : D → Bool} {u : D → Digit}


theorem alternating_nodes (hp : G.Planar) (h : G.PlainCubic) (k : D → Bool)
    (vertex : ∀ x, k (G.node x) = k x) (opposite : ∀ x, k (G.edge x) = !k x) :
    G.FourColorable := by
  let b : D → Bool := fun _ => false
  have pin : Pins G b := ⟨fun _ => rfl,fun _ _ => rfl⟩
  have hu : Flux G b (seed G b k) := seed_flux h.plain k vertex
    (fun x _ => by rw [opposite]; simp)
  exact colour_pins hp h pin hu (by intro x hx; contradiction)

omit [Fintype D] in
lemma triple_laps (f : D → D) (x : D) (k : ℕ) :
    total f (fun _ => 1) x (3*k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,total,total,total,triple_update,ih]

theorem lengths_in_threes (hp : G.Planar) (h : G.PlainCubic)
    (ht : ∀ x, 3 ∣ order G.face x) : G.FourColorable := by
  apply (signs_iff hp h).mp
  refine ⟨fun _ => 1,fun _ => (show (1 : Digit) ≠ 0 by decide),fun _ => rfl,?_⟩
  intro x
  obtain ⟨k,hk⟩ := ht x
  rw [hk]
  exact triple_laps _ _ _

theorem single_hub (hp : G.Planar) (hc : G.Connected) (h : G.PlainCubic)
    (hb : Pins G b) (ht : Spans G b) (root : D)
    (only : ∀ x, b x = true → G.cface root x) : G.FourColorable := by
  obtain ⟨u,hu⟩ := first_flux hp h.plain ht
  exact colour_pins hp h hb hu (leave_one hp hc h hb hu root (r := [])
    (fun x e => Or.inl (only x e)) (by simp))

lemma two_products : ∀ a b : Digit, a ≠ 0 → b ≠ 0 → a*b + a*b ≠ 0 := by decide

/-- Two controllable contributions at one of two pins suffice.
    This is a test on a single initial flux, without a balanced input. -/
theorem two_hubs (hp : G.Planar) (hc : G.Connected) (h : G.PlainCubic)
    (hb : Pins G b) (hu : Flux G b u) (x y : D)
    (only : ∀ w, b w = true → G.cface y w ∨ G.cface x w)
    {I : Type} [Fintype I] {j : D → I} (hj : Grouped G u j)
    {v w : I} (dif : v ≠ w)
    (a : matrix G u j x v ≠ 0) (d : matrix G u j x w ≠ 0) :
    G.FourColorable := by
  apply certified_colour hp hc h hb hu y (r := [x]) _ hj
  · refine ⟨[v,w],by simp [dif],rfl,?_⟩
    simp only [twice,perm,cuts,List.nil_append,List.append_nil,add_zero,mul_one]
    exact two_products _ _ a d
  · intro z e
    exact (only z e).imp_right (fun hz => ⟨x,List.mem_cons_self,hz⟩)

end Xinghan.Plane
