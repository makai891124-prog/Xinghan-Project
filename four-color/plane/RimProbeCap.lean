import RimProbeDiagonal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {R L : V → V → Prop} {a b c d x i j : V} {U S K W : Finset V}
variable {H J : Prop → Prop → Prop}
variable {u : Fin 4 → V} {f g : V → Hue}
variable {Q : V → V → Prop}

structure Cap (L Q : V → V → Prop) (S : Finset V) (x : V) (u : Fin 4 → V) : Prop where
  simple : Neighbours Q
  plan : Drawn Q
  names : CoversNames Q S
  rim : ApexRim Q x u
  sub : ∀ i j, L i j → Q i j
  miss : ∀ i j, L i j → i ≠ x ∧ j ≠ x

lemma Cap.separate (z : CriticalNet R S) (h : Cap L Q S x u) (r s : Fin 4) (d : r ≠ s) :
    apartAt L (u r) (u s) := by
  let m := fuse x (u r)
  have e := h.rim.spoke r
  have xne := h.simple.diff _ _ e
  obtain ⟨xs,v⟩ := h.names _ _ e
  have move (i : V) (b : i ∈ S) : m i ∈ S.erase x := by
    by_cases t : i = x
    · subst i; rw [show m x = u r from fuse_here _ _]
      exact Finset.mem_erase.mpr ⟨xne.symm,v⟩
    rw [show m i = i from ite_eq_right t]
    exact Finset.mem_erase.mpr ⟨t,b⟩
  have old : CoversNames (quotientAdj Q m) (S.erase x) := by
    rintro _ _ ⟨_,i,j,g,rfl,rfl⟩
    exact ⟨move _ (h.names _ _ g).1,move _ (h.names _ _ g).2⟩
  obtain ⟨f,p⟩ := palette_iff.mp (z.smaller (Finset.erase_ssubset xs)
    (quotient_undirected h.simple _) (collapse_edge h.plan e xne) old)
  refine ⟨f,?_,p _ _ ⟨fun y => d (h.rim.inj y),x,u s,h.rim.spoke s,fuse_here _ _,
    ite_eq_right (no_apex_on_rim h.simple h.rim s)⟩⟩
  intro i j a
  exact p _ _ (fixed_edge h.simple (m:=m) (ite_eq_right (h.miss _ _ a).1)
    (ite_eq_right (h.miss _ _ a).2) (h.sub _ _ a))

variable [Fintype V]

lemma Cap.ways (z : CriticalNet R S) (h : Cap L Q S x u) (q : SquareBand L u) :
    BothWays (squareRows L (u 0) (u 1) (u 2) (u 3)) :=
  square_ways (apex_disk h.simple h.plan h.rim h.sub h.miss) q
    (h.separate z 0 2 (by decide)) (h.separate z 1 3 (by decide))

end Frontier

end Xinghan.Plane
