import FifteenCutContract

/-!
同一组局部横档读数可以分开放在不同的整数坐标中。先拉回同一起点，再检查所有限制，可直接恢复每一段的定义域。
-/
namespace Xinghan.Marked.Cut

open Wheel

def allows (r : Nat) (v : Int) := r≤2 ∧ 0≤v ∧ v≤2 ∧ v+r≠2
def openAt (r : Nat) (d i : Nat) : Int := (i:Int)+d+r-1

theorem local_law (i d r : Nat) :
    (∃ v, advance r (d+i)=some v) ↔ allows r (openAt r d i) := by
  unfold allows openAt
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨u,t,k⟩ := (rule _ _ _).mp h
    unfold legal at k
    omega
  intro h
  refine ⟨d+i+r-1,(rule ..).mpr ⟨2-(d+i),by omega,?_⟩⟩
  unfold legal
  omega

def valid (s : Strip) (i : Int) :=
  ∀ (l : Strip) d r (v : Strip), s=l++(d,r)::v → allows r (i+shift (l++[(d,r)]))

theorem one_charge (d r : Nat) : shift [(d,r)]=(d:Int)+r-1 := by simp [shift]

theorem valid_one (d r : Nat) (w : Strip) (i : Int) :
    valid ((d,r)::w) i ↔
    allows r (i+shift [(d,r)]) ∧ valid w (i+shift [(d,r)]) := by
  constructor
  · intro a
    refine ⟨a [] d r w rfl,?_⟩
    intro l p q v e
    have u := a ([(d,r)]++l) p q v (by simp [e])
    rw [List.append_assoc,shift_join,←Int.add_assoc] at u
    exact u
  rintro ⟨b,t⟩ l p q v e
  cases l with
  | nil =>
    simp at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    exact b
  | cons g l =>
    obtain ⟨rfl,u⟩ := List.cons.inj e
    have k := t l p q v u
    change allows q (i+shift ([(d,r)]++(l++[(p,q)])))
    rw [shift_join,← Int.add_assoc]
    exact k

theorem valid_iff (s : Strip) (i : Nat) :
    valid s i ↔ ∃ v, flow s i=some v := by
  induction s generalizing i with
  | nil => simp [valid,flow]
  | cons p s ih =>
    obtain ⟨d,r⟩ := p
    have k : (i:Int)+shift [(d,r)]=openAt r d i := by rw [one_charge,openAt];omega
    rw [valid_one]
    have a : allows r ((i:Int)+shift [(d,r)]) ↔ ∃ v, advance r (d+i)=some v := by
      rw [k,local_law]
    simp only [a,flow]
    cases e : advance r (d+i) with
    | none => simp
    | some v =>
      have z : flow [(d,r)] i=some v := by simp [flow,e]
      rw [displacement z,ih]
      simp

theorem alive_iff (s : Strip) (i : Nat) : alive s i=1 ↔ valid s i := by
  rw [valid_iff,alive]
  cases flow s i <;> simp


def changed (s : Strip) (i : Int) (f : Nat → Int) :=
  ∀ (l : Strip) d r (v : Strip), s=l++(d,r)::v →
    allows r (i + (shift (l++[(d,r)]) + f (l.length+1) - f 0) - f (l.length+1))

theorem gauge (s : Strip) (f : Nat → Int) (i : Int) :
    changed s (i+f 0) f ↔ valid s i := by
  unfold changed valid
  have k (v b : Int) : i+f 0+(v+b-f 0)-b = i+v := by omega
  simp only [k]

theorem carried (s : Strip) (f : Nat → Int) (i : Nat) :
    changed s ((i:Int)+f 0) f ↔ ∃ v, flow s i=some v := by
  rw [gauge,valid_iff]

def stops (s : Strip) (p : Strip × Nat) (i : Nat) :=
  (∃ l d v, s=l++(d,p.2)::v ∧ p.1=l++[(d,p.2)]) ∧
  ¬allows p.2 ((i:Int)+shift p.1)

theorem blocked (s : Strip) (i : Nat) :
    flow s i=none ↔ ∃ p, stops s p i := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro h
    have a : valid s i := by
      intro l d r v m
      apply Classical.byContradiction
      intro u
      exact h ⟨(l++[(d,r)],r),⟨l,d,v,m,rfl⟩,u⟩
    obtain ⟨v,z⟩ := (valid_iff ..).mp a
    rw [e] at z;cases z
  rintro ⟨p,⟨l,d,v,m,c⟩,t⟩
  cases e : flow s i with
  | none => rfl
  | some j =>
    have a := (valid_iff ..).mpr ⟨j,e⟩
    apply False.elim
    apply t
    rw [c];exact a _ _ _ _ m

theorem no_domain (s : Strip) : dom s=0 ↔
    ∃ a b c, stops s a 0 ∧ stops s b 1 ∧ stops s c 2 := by
  have z (i : Nat) : alive s i=0 ↔ ∃ p, stops s p i := by
    rw [← blocked,alive];cases flow s i <;> simp
  constructor
  · intro e
    unfold dom at e
    obtain ⟨a,u⟩ := (z 0).mp (by omega)
    obtain ⟨b,v⟩ := (z 1).mp (by omega)
    obtain ⟨c,w⟩ := (z 2).mp (by omega)
    exact ⟨a,b,c,u,v,w⟩
  rintro ⟨a,b,c,u,v,w⟩
  rw [dom,(z _).mpr ⟨_,u⟩,(z _).mpr ⟨_,v⟩,(z _).mpr ⟨_,w⟩]

end Xinghan.Marked.Cut
