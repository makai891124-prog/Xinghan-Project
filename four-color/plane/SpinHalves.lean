import SpinAxes

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {a b c d i x y : V} {T : Tables V} {f g : V → Hue}


variable {E : Finset (V × V)}

def down (u : Hue) := shear true (fun _ => True) u

lemma down_eq (u : Hue) : down u = (!u.1,u.2) := by
  rw [down,shear,ite_eq_left trivial]
  rfl

def low (u v : Hue) := u.1 = false ∧ v.1 = false

def agreeHere (u v : Hue) := low u v ∧ u = v

lemma c_half (u v : Hue) :
    tally (agreeHere u v) + tally (agreeHere (down u) (down v)) = tally (u = v) ∧
    tally (low u v) + tally (low (down u) (down v)) = tally (u.1 = v.1) := by
  obtain ⟨p,q⟩ := u
  obtain ⟨r,s⟩ := v
  cases p <;> cases r <;> simp [agreeHere,low,tally,down_eq]

def darkBoth (T : Tables V) (a b : V) := ∑ f ∈ T, tally (low (f a) (f b))

def darkEq (T : Tables V) (a b : V) := ∑ f ∈ T, tally (agreeHere (f a) (f b))

lemma halve (m : Flexible E T) (a b : V) :
    coinc T a b = 2 * darkEq T a b ∧ sameBit T a b = 2 * darkBoth T a b := by
  have std (P : Hue → Hue → Prop) (Q : Hue → Hue → Prop)
      (h : ∀ u v, tally (P u v) + tally (P (down u) (down v)) = tally (Q u v)) :
      (∑ f ∈ T, tally (Q (f a) (f b))) = 2 * ∑ f ∈ T, tally (P (f a) (f b)) := by
    have e : (∑ f ∈ T, tally (P (down (f a)) (down (f b)))) = ∑ f ∈ T, tally (P (f a) (f b)) :=
      shear_sum m true (fun _ => True) (fun g => tally (P (g a) (g b)))
    have d := Finset.sum_congr (s₁:=T) rfl (fun f _ => h (f a) (f b))
    rw [Finset.sum_add_distrib,e,←two_mul] at d
    exact d.symm
  exact ⟨std agreeHere Eq (fun u v => (c_half u v).1),
    std low (fun u v => u.1 = v.1) (fun u v => (c_half u v).2)⟩

variable [Fintype V]

def changeA (R : V → V → Prop) (a : V) (f : V → Hue) :=
  untilAt false (band R a · f) f

lemma changeA_first (R : V → V → Prop) (a : V) (f : V → Hue) :
    firstMap (changeA R a f) = firstMap f :=
  lane_unchanged false _ f

lemma changeA_twice (R : V → V → Prop) (a : V) (f : V → Hue) :
    changeA R a (changeA R a f) = f := by
  rw [changeA]
  simp only [band,changeA_first]
  exact inverse_until _ _ f

lemma changeA_member (m : Flexible (allEdges R) T) (a : V) (t : f ∈ T) :
    changeA R a f ∈ T :=
  m false _ t _ (fun _ _ h g => connect_trans g h)

end Spin

end Xinghan.Plane
