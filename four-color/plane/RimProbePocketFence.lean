import RimProbePocketEdges

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}
variable {w₀ : Fin 10 → V}
variable {p : Fin 5 → V}
variable {r : Fin 10}

variable [Fintype V]

theorem Petals.short_chord (z : CriticalNet R S) (h : Petals R x p w₀)
    (a : r = 2 ∨ r = 4) : ¬R (w₀ 0) (w₀ r) := by
  intro d
  let K := petalSet x p
  let U := pocket R K S (w₀ 0) (w₀ 1) (w₀ r)
  let m := smallMouth w₀ p r
  have t : 1 < r := by omega
  have o : r ≤ 4 := by omega
  have notP (i : Fin 5) : p i ∉ U :=
    fun k => (pocket_avoid k).1 (petals_have x p i)
  have gate (i : V) (k : i ∈ U) : i ∉ fourSet m := by
    obtain ⟨_,v,w⟩ := pocket_avoid k
    intro n
    rcases four_mem.mp n with e|e|e|e
    · exact v e
    · exact notP 0 ((show i = p 0 from e) ▸ k)
    · exact notP 1 ((show i = p 1 from e) ▸ k)
    · exact w e
  have xn : x ∉ fourSet m := by
    intro n
    rcases four_mem.mp n with e|e|e|e
    · exact h.disjoint 0 (show w₀ 0 ∈ K from (show x = w₀ 0 from e) ▸ h.core.root)
    · exact z.simple.diff _ _ (h.radial 0) e
    · exact z.simple.diff _ _ (h.radial 1) e
    · exact h.disjoint r (show w₀ r ∈ K from (show x = w₀ r from e) ▸ h.core.root)
  apply no_square_fence z (h.band z.simple a d) (h.mouth_inj z.simple d)
  refine ⟨U,fun {i} k => Finset.mem_sdiff.mpr ⟨(in_pocket.mp k).1,gate i k⟩,?_,?_,?_⟩
  · have k := (z.names _ _ (h.step (i:=0) (j:=1) rfl)).2
    exact ⟨_,in_pocket.mpr ⟨k,.start ⟨h.disjoint 1,h.outside.ne (by decide),h.outside.ne t.ne⟩⟩⟩
  · exact ⟨x,Finset.mem_sdiff.mpr ⟨(z.names _ _ (h.radial 0)).1,mt Finset.mem_union.mp
      (not_or.mpr ⟨fun k => (pocket_avoid k).1 h.core.root,xn⟩)⟩⟩
  intro i hi j hj e
  have l : ∀ k, i = w₀ k → k ≠ 0 ∧ k < 4 := by
    intro k w
    have y : w₀ k ∈ U := w ▸ hi
    refine ⟨fun eq => (pocket_avoid hi).2.1 (w.trans (congrArg w₀ eq)),?_⟩
    have s := pocket_short (h.surround.arc z.simple z.drawn h.core)
      (a:=0) (by decide : (0 : Fin 10) < 1) t ⟨d,h.disjoint 0,h.disjoint r⟩ y
    exact lt_of_lt_of_le s o
  apply four_mem.mpr
  rcases pocket_exit hi (z.names _ _ e).2 e hj with b|b|b
  · have g := h.near_contact (pocket_avoid hi).1 b (z.simple.back _ _ e) l
    exact .inr (g.imp_right (fun y => .inl y))
  · exact .inl b
  · exact .inr (.inr (.inr b))

end Frontier

end Xinghan.Plane
