import RimProbeTwinBlank

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable [Fintype V]

theorem FullFan.twin_one (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ l, JointAt p R x l (q l))
    (m : (friends R S (p (i+1))).card = 6) (n : (holes R x).card < 2880)
    (s : Fin 5) (c d : Bool) (a : Hue) :
    let U := twinPair (holes R x) p (afterJoint q) s i (i+1) c d
    (U.filter fun f => f x = a).card = 1 := by
  have b := h.gap_level z k m n
  have t := h.twin_size z.toCriticalNet k s i (i+1) c d a
  dsimp only at t ⊢
  rw [b.1,b.2] at t
  split at t <;> omega

theorem FullFan.twin_locked (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ l, JointAt p R x l (q l))
    (m : (friends R S (p (i+1))).card = 6) (n : (holes R x).card < 2880)
    (u : f ∈ labelsOn (holes R x) p s) (w : g ∈ labelsOn (holes R x) p s)
    (b : f x = g x) (a : f (afterJoint q i) = g (afterJoint q i))
    (d : f (afterJoint q (i+1)) = g (afterJoint q (i+1))) : f = g := by
  have l := h.joint_views z.toCriticalNet k
  obtain ⟨r,t⟩ := Finset.mem_filter.mp u
  obtain ⟨β,v⟩ := l.record (s:=s) r t
  have o := h.twin_one z k m n s (β i) (β (i+1)) (f x)
  obtain ⟨j,e⟩ := Finset.card_eq_one.mp o
  have c : f = j := Finset.mem_singleton.mp (e ▸ Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨u,orbit_at v _,orbit_at v _⟩,rfl⟩)
  have y : g = j := Finset.mem_singleton.mp (e ▸ Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨w,a.symm.trans (orbit_at v _),d.symm.trans (orbit_at v _)⟩,b.symm⟩)
  exact c.trans y.symm

end Frontier

end Xinghan.Plane
