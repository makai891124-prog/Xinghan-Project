import RimProbeForkPaint

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

open Spin Canopy
variable {p : Fin 5 → V} {s r m : Fin 5} {Q : V → V → Prop}
variable {f g : V → Hue}
variable {a₁ b₁ c₁ d₁ : V}

lemma FullFan.kept (z : CriticalNet R S) (h : FullFan R x p) (s : Fin 5)
    (e : R (p s) v) (d : v ≠ x) :
    contractAt R x (p 0) (p s) v :=
  fixed_edge z.simple (m:=fuse x (p 0)) (ite_eq_right (no_apex_on_rim z.simple h.toApexRim s))
    (ite_eq_right d) e

lemma FullFan.joined (z : CriticalNet R S) (h : FullFan R x p) (s : Fin 5) (a : 0 ≠ s) :
    contractAt R x (p 0) (p 0) (p s) :=
  ⟨h.inj.ne a,x,_,h.spoke s,fuse_here _ _,
    ite_eq_right (no_apex_on_rim z.simple h.toApexRim s)⟩

theorem FullFan.arc (z : CriticalNet R S) (h : FullFan R x p) :
    FourArc (contractAt R x (p 0)) (p 0) (p 1) (p 2) (p 3) (p 4) := by
  have i := no_apex_on_rim z.simple h.toApexRim
  refine ⟨?_,h.joined z _ (by decide),h.joined z _ (by decide),
    h.joined z _ (by decide),h.joined z _ (by decide),
    h.kept z 1 (h.next_five 1) (i 2),h.kept z 2 (h.next_five 2) (i 3),
    h.kept z 3 (h.next_five 3) (i 4)⟩
  exact four_inj (h.inj.ne (by decide)) (h.inj.ne (by decide)) (h.inj.ne (by decide))
    (h.inj.ne (by decide)) (h.inj.ne (by decide)) (h.inj.ne (by decide))

lemma FullFan.new_friends (z : CriticalNet R S) (h : FullFan R x p) :
    insert (p 2) (insert (p 3) ((friends R S (p 0)).erase x)) ⊆
      friends (contractAt R x (p 0)) (S.erase x) (p 0) := by
  have mid (i : Fin 5) (r : 0 ≠ i) :
      p i ∈ friends (contractAt R x (p 0)) (S.erase x) (p 0) :=
    friend_mem.mpr ⟨Finset.mem_erase.mpr
      ⟨(z.simple.diff _ _ (h.spoke i)).symm,(z.names _ _ (h.spoke i)).2⟩,h.joined z i r⟩
  refine Finset.insert_subset (mid 2 (by decide)) (Finset.insert_subset (mid 3 (by decide)) ?_)
  intro j r
  obtain ⟨a,b⟩ := Finset.mem_erase.mp r
  obtain ⟨m,e⟩ := friend_mem.mp b
  exact friend_mem.mpr ⟨Finset.mem_erase.mpr ⟨a,m⟩,h.kept z 0 e a⟩

end Frontier

end Xinghan.Plane
