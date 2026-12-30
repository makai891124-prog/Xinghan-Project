import TreeRotate

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

variable {L M N A B C : Shape} {I J K H : Prop}

variable {X Y Z P Q n i j a₁ a₂ : ℕ} {S W : List ℕ}
variable {E F : List (ℕ × ℕ)} {e f : ℕ × ℕ} {D : ℕ → Bool}

variable {d h : Fin n → Bool} {k : ℕ → Bool} {i₁ j₁ : Bool}

variable {p' q' x' y' : Hue}

lemma together (h : shared T U) : ∃ x s y, Strip T x s y ∧ Strip U x s y :=
  ⟨_,(shared_strip (false,false)).mp h⟩

lemma same_ends (h : shared T U) (k : p ≠ q) : meet T U p q p q := by
  obtain ⟨x,s,y,a,b⟩ := together h
  have n := strip_ne a
  exact move_meet (by simp [same,n,n.symm,k,k.symm]) (show meet T U x y x y from ⟨_,a,b⟩)

lemma same_first (h : shared (fork T leaf) (endWith leaf U))
    (k : p ≠ q) (g : p ≠ y) (t : y ≠ q) : meet T U p q p y := by
  obtain ⟨P,s,Q,a,b⟩ := together h
  cases a with
  | split u w d =>
    cases w
    rename_i W Z _
    have n := strip_ne u
    obtain ⟨v,Y,e,i,j⟩ := cast_off_right b
    obtain ⟨rfl,rfl⟩ := last_entry e
    exact move_meet (by simp [same,d,d.symm,n,i.symm,k,k.symm,g,t.symm])
      (show meet T U P Q P _ from ⟨_,u,j⟩)

lemma same_last (h : shared (fork leaf T) (beginWith leaf U))
    (k : p ≠ q) (g : x ≠ q) (t : x ≠ p) : meet T U p q x q := by
  obtain ⟨P,s,Q,a,b⟩ := together h
  cases a with
  | split u w d =>
    cases u
    rename_i X W _
    obtain ⟨z,v,e,i,j⟩ := cast_off_left b
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    have n := strip_ne w
    exact move_meet (by simp [same,d,n,n.symm,i,k,g,g.symm,t.symm])
      (show meet T U P Q X Q from ⟨_,w,j⟩)

def projects (T U : Shape) (i : Bool) :=
  ∃ p q x y, apart p q x y ∧ meet T U p q x y ∧ bar x q = i

theorem project_zero (h : shared (around T leaf) (endWith leaf U)) :
    projects T U false := by
  obtain ⟨p,s,q,a,b⟩ := together h
  have g := strip_ne a
  obtain ⟨t,y,w,rfl,u,v⟩ := around_strip a
  cases v
  obtain ⟨l,z,e,i,j⟩ := cast_off_right b
  obtain ⟨rfl,rfl⟩ := last_entry e
  exact ⟨p,q,q,y,⟨g,strip_ne u,g.symm,i⟩,⟨_,u,j⟩,bar_zero.mpr rfl⟩

theorem project_one (h : shared (fork leaf (fork T leaf)) (beginWith leaf (endWith leaf U))) :
    projects T U true := by
  obtain ⟨p,s,q,a,b⟩ := together h
  cases a with
  | split u w d =>
    have r := strip_ne u
    cases u
    have m := strip_ne w
    obtain ⟨z,v,e,i,j⟩ := cast_off_left b
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    cases w with
    | split a' b' g =>
      cases b'
      obtain ⟨l,k,f,c,h⟩ := cast_off_right j
      obtain ⟨rfl,rfl⟩ := last_entry f
      exact ⟨_,_,_,_,⟨d,strip_ne a',r.symm,c⟩,⟨_,a',h⟩,bar_one.mpr m⟩

end Canopy

end Xinghan.Plane
