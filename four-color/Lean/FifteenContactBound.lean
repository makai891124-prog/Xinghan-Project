import FifteenContactTop

/-!
从一份非零稀疏表恢复单个三边接口的类别。辅以可计算的次数检查，
不必在每个实例上再假定负次数的消失。
-/

namespace Xinghan.Marked.Contact
open Q

variable {n m : Nat} {D k : Int} {l : Cloud n}
  {allow : (Points n → Q) → Prop} {p : P}

structure Bound (D : Int) (l : Cloud n) (m : Nat) : Prop where
  nd : (l.map Prod.fst).Nodup
  limit : bounded l m
  real : ∃ u, atTop l m u
  cap : D ≤ (m : Int)+3
  low : D = (m : Int)+3 → ¬ varyAt l m .z

structure StarDots (allow : (Points n → Q) → Prop) : Prop extends Actual allow where
  stars : ∀ u, allow (fun _ => exp u)

theorem lawful (s : StarDots allow) (v : Bound D l m) : Law (data D l allow) := by
  apply of_cloud D l s.stars
  intro j x g pos trip
  cases x with
  | dark => rfl
  | exp u =>
    have g' : Can (data D l allow) j u := g
    have := above s.toActual v.limit g'
    have := v.cap
    have room : D = (m : Int)+3 := by omega
    have off := v.low room
    by_cases e : u = .z
    · rw [e];rfl
    exact False.elim (off ((sharp s.toActual (show (m : Int)+j=D by omega) v.limit v.nd).mp
      ⟨u,g',e⟩))

def answer (D : Int) (l : Cloud n) (m : Nat) (k : Int) (p : P) :=
  (m : Int)+k < D ∨ (m : Int)+k = D ∧ varyAt l m p

def predict (D : Int) (l : Cloud n) (m : Nat) : View :=
  ⟨(m : Int)+3=D,answer D l m 2,answer D l m 1,answer D l m 0 .z⟩

theorem escape (s : StarDots allow) (v : Bound D l m) :
    Avoid (data D l allow) k p ↔ answer D l m k p := by
  constructor
  · rintro ⟨u,y,t⟩
    have := above s.toActual v.limit y
    by_cases e : (m : Int)+k=D
    · exact Or.inr ⟨e,(sharp s.toActual e v.limit v.nd).mp ⟨u,y,t⟩⟩
    exact Or.inl (by omega)
  rintro (lt|⟨e,atEnd⟩)
  · obtain ⟨u,r⟩ := v.real
    have pos : (m : Int)+(D-m)=D := by omega
    exact lower (lawful s v) (at_top_actual s.toActual pos r) (by omega) _
  exact (sharp s.toActual e v.limit v.nd).mpr atEnd

theorem at_three (s : StarDots allow) (v : Bound D l m) :
    Can (data D l allow) 3 .z ↔ (m : Int)+3=D := by
  constructor
  · intro x
    have := above s.toActual v.limit x
    have := v.cap
    omega
  intro eq
  obtain ⟨u,w⟩ := v.real
  have y := at_top_actual s.toActual eq w
  exact floorTest (lawful s v) y ▸ y

theorem from_top (s : StarDots allow) (v : Bound D l m) :
    view (data D l allow) = predict D l m := by
  have eq (i : Int) : Avoid (data D l allow) i = answer D l m i :=
    funext fun _ => propext (escape s v)
  rw [view,predict,at_three s v,eq 2,eq 1,eq 0]

theorem label_ok {c : Kind} (s : StarDots allow) (v : Bound D l m)
    (got : predict D l m = behavior c) : kind (data D l allow) = c := by
  rw [kind,from_top s v,got,unique]

end Xinghan.Marked.Contact
