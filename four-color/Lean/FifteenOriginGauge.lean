import FifteenOriginEquivalence

/-!
每一步有自己的原点和标定，同一步的首尾使用同一读法。即使随时间独立变化，闭路上的变色次数奇偶仍然给出同一份二倍有向面积奇偶。
-/
namespace Xinghan.Marked.Moving

open Exchange Compass DASMobius

variable {S : Type} {A : S → S → Prop} {i j : S}
variable {n : Nat} {w v : S → S → Bool} {b : Bool} {p : Fin n → S}

structure MovingFrame where
  read : Q → Q
  faithful : ∀ a b, read a = read b → a=b

def shift (t : Q) (s : P) : MovingFrame :=
  { read := fun q => Q.exp s * (q+t)
    faithful := by
      intro a b h
      have k := congrArg (fun x => Q.exp (-s)*x+t) h
      have x (z : Q) : Q.exp (-s)*(Q.exp s*(z+t))+t = z := by
        rw [← massoc,prodQ (Q.exp (-s)),← exp_add,pn]
        change (1:Q)*(z+t)+t = z
        rw [one_mul,assocQ,doubleQ,add0]
      exact (x a).symm.trans (k.trans (x b)) }

def sensed (h : 0 < n) (p : Fin n → S) (c : S → Q) (t : Fin n → MovingFrame) : Z2Bundle n :=
  fun i => spin (decide ((t i).read (c (p i)) ≠ (t i).read (c (p (Compass.step h i)))))

theorem preserve (m : MovingFrame) (x y : Q) :
    (m.read x = m.read y) ↔ x=y :=
  ⟨m.faithful x y,fun e => congrArg m.read e⟩

theorem moving (h : 0 < n) (p : Fin n → S) (c : S → Q) (t : Fin n → MovingFrame) :
    sensed h p c t = circuit h p (apart c) := by
  funext i
  simp only [sensed,circuit,apart_def,ne_eq,preserve]

theorem sensor_area (h : 0 < n) (p : Fin n → S) (x y : S → Int) (t : Fin n → MovingFrame) :
    holonomy (sensed h p (parityLabel x y) t) = spin (low (twiceArea h p x y)) := by
  rw [moving,← circuit_eq,parity_pair,shoelace]

end Xinghan.Marked.Moving
