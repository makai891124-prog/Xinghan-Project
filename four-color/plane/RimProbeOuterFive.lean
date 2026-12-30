import RimProbeOuterEnds

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable [NeZero n] {K S : Finset V} {v w y : V} {q : Fin n → V}

variable [Fintype V]

theorem outer_five (h : FullFan R x u) (d : 3 ≤ n) (z : MaximalNet R S)
    (g : ∀ i, outerVertex R x u i (q i)) (a : (friends R S (u i)).card = 5)
    (e : R (u i) v) :
    v = q i ∨ v = q (i+1) ∨ v = x ∨ v = u (i-1) ∨ v = u (i+1) := by
  let M : Finset V := {x,u (i-1),u (i+1)}
  let B : Finset V := insert (q i) (insert (q (i+1)) M)
  have sub : B ⊆ friends R S (u i) := by
    intro w r
    have t : R (u i) w := by
      simp only [B,M,Finset.mem_insert,Finset.mem_singleton] at r
      rcases r with rfl|rfl|rfl|rfl|rfl
      · exact (g _).1.2
      · exact outer_next g _
      · exact z.simple.back _ _ (h.spoke _)
      · exact z.simple.back _ _ (h.backward d _)
      · exact h.forward d _
    exact friend_mem.mpr ⟨(z.names _ _ t).2,t⟩
  have t : M.card = 3 := Finset.card_eq_three.mpr
    ⟨x,u (i-1),u (i+1),z.simple.diff _ _ (h.spoke _),z.simple.diff _ _ (h.spoke _),
      h.inj.ne (ring_distinct d _),rfl⟩
  have y (k : Fin n) : q k ∉ M := by
    simp only [M,Finset.mem_insert,Finset.mem_singleton]
    have l := (g k).separate h d z.toCriticalNet
    exact not_or.mpr ⟨(g k).2,not_or.mpr ⟨l _,l _⟩⟩
  have f : q i ∉ insert (q (i+1)) M := mt Finset.mem_insert.mp (not_or.mpr
    ⟨(outer_injective h d z g).ne (fun t =>
      z.simple.diff _ _ (h.forward d i) (congrArg u t)),y _⟩)
  have r : B.card = 5 := by
    unfold B
    rw [Finset.card_insert_of_notMem f,Finset.card_insert_of_notMem (y _),t]
  have k : B = friends R S (u i) := Finset.eq_of_subset_of_card_le sub (a.trans r.symm).le
  have m : v ∈ B := k.symm ▸ friend_mem.mpr ⟨(z.names _ _ e).2,e⟩
  simpa only [B,M,Finset.mem_insert,Finset.mem_singleton] using m

end Frontier

end Xinghan.Plane
