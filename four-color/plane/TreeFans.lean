import TreeCurve

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

def fanL : ℕ → Shape
  | 0 => leaf
  | n+1 => fork (fanL n) leaf

def fanR : ℕ → Shape
  | 0 => leaf
  | n+1 => fork leaf (fanR n)

lemma fan_deg (n : ℕ) : deg (fanL n) = n ∧ deg (fanR n) = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [fanL,fanR,deg,ih,Nat.add_comm]

def walk (x : Hue) : List Hue → Hue → Prop
  | [], y => x ≠ y
  | z :: t, y => x ≠ z ∧ walk z t y

lemma walk_join : walk x (s ++ z :: t) y ↔ walk x s z ∧ walk z t y := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih => rw [List.cons_append,walk,walk,ih,and_assoc]

lemma walk_strip (k : Strip T x s y) : walk x s y := by
  induction k with
  | base h => exact h
  | split _ _ _ ih ik => exact walk_join.mpr ⟨ih,ik⟩

lemma right_strip (k : walk x s y) (h : x ≠ y) (f : y ∉ s) :
    Strip (fanR s.length) x s y := by
  induction s generalizing x with
  | nil => exact .base h
  | cons a s ih =>
    rw [walk] at k
    rw [List.mem_cons,not_or] at f
    exact Strip.split (.base k.1) (ih k.2 (Ne.symm f.1) f.2) h

lemma left_strip (k : walk x s y) (h : x ≠ y) (f : x ∉ s) :
    Strip (fanL s.length) x s y := by
  induction s using List.reverseRecOn generalizing y with
  | nil => exact .base h
  | append_singleton s a ih =>
    obtain ⟨v,w⟩ := walk_join.mp k
    rw [List.mem_append,List.mem_singleton,not_or] at f
    rw [List.length_append,List.length_singleton,fanL]
    exact Strip.split (ih v f.2 f.1) (.base w) h

theorem avoiding (T : Shape) (p : Hue) (h : x ≠ y) : ∃ s, Strip T x s y ∧ p ∉ s := by
  induction T generalizing x y with
  | leaf => exact ⟨[],.base h,List.not_mem_nil⟩
  | fork l r il ir =>
    obtain ⟨z,i,j,v⟩ := Kempe.three_miss x y p
    obtain ⟨s,k,g⟩ := il i.symm
    obtain ⟨t,n,w⟩ := ir j
    exact ⟨_,.split k n h,by simp [g,w,v.symm]⟩

theorem each_fan (T : Shape) : shared T (fanL (deg T)) ∧ shared T (fanR (deg T)) := by
  have h : (false,false) ≠ (true,true) := by decide
  obtain ⟨_,k,g⟩ := avoiding T h (p:=(false,false))
  obtain ⟨_,j,v⟩ := avoiding T h (p:=(true,true))
  exact ⟨strip_shared k (by rw [←strip_len k]; exact left_strip (walk_strip k) h g),
    strip_shared j (by rw [←strip_len j]; exact right_strip (walk_strip j) h v)⟩

end Canopy

end Xinghan.Plane
