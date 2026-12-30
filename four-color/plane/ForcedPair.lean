import TwinSides

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

variable {c d e h l : V} {f : V → Hue}

variable {u : Hue}

lemma spare_of_three (a b c : Hue) :
    ∃ d : Hue, a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  have h := three_rim (w:=seats a b c a b) (a:=a) (b:=b) (c:=c)
    (by intro j;cases j <;> simp [seats])
  obtain ⟨d,m⟩ := h
  exact ⟨d,m .p,m .q,m .r⟩

theorem restore_sides (r : Neighbours R) (s : CoversNames R S)
    (k : TwinSides R x i a b c d e h l) (p : exteriorRow R x i a b e h f)
    (u₀ : u = f c ∨ u = f d) (u₁ : u ≠ f e) (u₂ : u ≠ f l) :
    Boundary.Colorable R := by
  have q := replace_first r s k p u₀ u₁ u₂
  obtain ⟨v,av,cv,dv⟩ := spare_of_three (f a) (f c) (f d)
  have uv : u ≠ v := fun m =>
    u₀.elim (fun e => cv (e.symm.trans m)) (fun e => dv (e.symm.trans m))
  let _ : DecidableEq Hue := fun i j => Classical.propDecidable (i = j)
  refine ⟨_,restore_vertex r s q (a:=v) ?_⟩
  intro m
  obtain ⟨j,w,t⟩ := Finset.mem_image.mp m
  rw [resetAt] at t
  split at t
  · exact uv t
  next n =>
    rcases k.west _ (friend_mem.mp w).2 with y|y|y|y|y
    · exact n y
    · exact av (y ▸ t)
    · exact av (p.2.1.trans (y ▸ t))
    · exact cv (y ▸ t)
    · exact dv (y ▸ t)

def sameUnordered (f : V → Hue) (c d e l : V) :=
  (f c = f e ∧ f d = f l) ∨ (f c = f l ∧ f d = f e)

theorem forced_pair (r : Neighbours R) (s : CoversNames R S)
    (k : TwinSides R x i a b c d e h l) (p : exteriorRow R x i a b e h f)
    (bad : ¬Boundary.Colorable R) : sameUnordered f c d e l := by
  have t (u : Hue) (m : u = f c ∨ u = f d) : u = f e ∨ u = f l := by
    by_contra n
    exact bad (restore_sides r s k p m (not_or.mp n).1 (not_or.mp n).2)
  have ne := (exterior_triangle r k p).2.2
  rcases t _ (.inl rfl) with q|q <;> rcases t _ (.inr rfl) with v|v
  · exact False.elim (ne (q.trans v.symm))
  · exact .inl ⟨q,v⟩
  · exact .inr ⟨q,v⟩
  · exact False.elim (ne (q.trans v.symm))

end Xinghan.Plane
