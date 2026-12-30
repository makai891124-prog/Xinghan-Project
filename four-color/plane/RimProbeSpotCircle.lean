import RimProbeSpotBridge

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable [Fintype V]

omit [Fintype V] in
lemma make_six (z : CriticalNet R S) (m : (friends R S x).card = 6)
    (b : ∀ i : Fin 6, R (u i) (u (i+1))) (d : ∀ v, v ∈ friends R S x ↔ ∃ i, u i = v) :
    FullFan R x u := by
  have e : Finset.univ.image u = friends R S x := by
    ext v
    simp only [Finset.mem_image,Finset.mem_univ,true_and,d]
  have a : (Finset.univ.image u).card = (Finset.univ : Finset (Fin 6)).card := by
    rw [e,m,Finset.card_univ,Fintype.card_fin]
  have r : Injective u := fun _ _ h =>
    Finset.card_image_iff.mp a (Finset.mem_univ _) (Finset.mem_univ _) h
  refine ⟨⟨r,fun i => (friend_mem.mp ((d _).mpr ⟨i,rfl⟩)).2,?_,?_⟩,
    fun v t => (d v).mp (friend_mem.mpr ⟨(z.names _ _ t).2,t⟩)⟩
  · intro i j k
    rw [← show i+1 = j from Fin.ext (by omega)]
    exact b _
  intro i j k l
  rw [← show i+1 = j from Fin.ext (by omega)]
  exact b _

def roundSix (x : V) (p q : Fin 5 → V) (s : Fin 5) (v : V) : Fin 6 → V :=
  six x (p (s-1)) (q s) v (q (s+1)) (p (s+1))

theorem ExtraAt.six_fan (d : ExtraAt R x p q s v) (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ i, JointAt p R x i (q i)) (m : (friends R S (p s)).card = 6) :
    FullFan R (p s) (roundSix x p q s v) := by
  apply make_six z.toCriticalNet m
  · have a := d.sides h z g m
    intro i
    match i with
    | 0 => exact h.spoke _
    | 1 => exact (g s).1.1
    | 2 => exact a.1
    | 3 => exact a.2
    | 4 => exact z.simple.back _ _ (g (s+1)).1.2
    | 5 => exact z.simple.back _ _ (h.spoke _)
  intro w
  rw [six_exact h z g m d,Finset.mem_insert,base_mem]
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨3,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    exact ⟨5,rfl⟩
  rintro ⟨i,rfl⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [roundSix,six]

end Frontier

end Xinghan.Plane
