import RimProbeNoCut

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable [Fintype V]

theorem ApexRim.uncross (z : CriticalNet R S) (h : ApexRim R x u)
    (e : a < b) (f : b < c) (g : c < d) :
    Kempe.Noncrossing (outOf R {x}) (u a) (u b) (u c) (u d) := by
  apply apex_split z.simple z.drawn h (fun _ _ s => s.1) _ e f g
  exact fun _ _ s => ⟨fun t => s.2.1 (Finset.mem_singleton.mpr t),
    fun t => s.2.2 (Finset.mem_singleton.mpr t)⟩

/-- A two-edge path through an outside vertex cannot bypass a spoke on each side. -/
theorem ApexRim.bypass (z : CriticalNet R S) (h : ApexRim R x u)
    (off : y ≠ x) (far : ∀ i, u i ≠ y) (e : R (u a) y) (f : R (u c) y)
    (ac : a ≠ c) (ab : b ≠ a) (bc : b ≠ c) (ad : d ≠ a) (dc : d ≠ c) :
    ¬Kempe.Noncrossing (outOf R {x}) (u a) (u b) (u c) (u d) := by
  let v := fourSlots x (u a) y (u c)
  let K := fourSet v
  have rim : SquareBand R v :=
    ⟨h.spoke a,e,z.simple.back _ _ f,z.simple.back _ _ (h.spoke c)⟩
  have q (i) := no_apex_on_rim z.simple h i
  have inj : Injective v := four_inj (q a).symm off.symm (q c).symm (far a)
    (h.inj.ne ac) (far c).symm
  have n (i : Fin n) (t : i ≠ a) (s : i ≠ c) : u i ∉ K := by
    intro r
    rcases four_mem.mp r with l|l|l|l
    · exact q i l
    · exact t (h.inj l)
    · exact far i l
    · exact s (h.inj l)
  have v₁ := uncut_path z (no_square_fence z rim inj)
    (z.names _ _ (h.spoke b)).2 (z.names _ _ (h.spoke d)).2 (n b ab bc) (n d ad dc)
  have out := outside_walk (show x ∈ K from four_in_set v 0) (n b ab bc) v₁
  have o : y ∉ ({x} : Finset V) := mt Finset.mem_singleton.mp off
  have p : Over R x (u a) (u c) K := by
    have j : Over R x (u a) (u a) K := .start (four_in_set v 1)
    exact (Kempe.Walk.step j (.inl ⟨e,mt Finset.mem_singleton.mp (q _),o⟩)
      (four_in_set v 2)).step
        (.inl ⟨z.simple.back _ _ f,o,mt Finset.mem_singleton.mp (q _)⟩) (four_in_set v 3)
  exact fun no => no ⟨_,_,p,out,fun _ t s => s t⟩

end Frontier

end Xinghan.Plane
