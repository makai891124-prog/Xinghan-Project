import TreeGuard

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

def fits (p q : Hue) (T : Shape) (n : ℕ) (x y : Hue) :=
  ∃ (s : List Hue) (z : Hue) (t : List Hue), s.length = n ∧ Strip T x (s ++ z :: t) y ∧
    p ∉ s ∧ z ≠ p ∧ z ≠ q ∧ q ∉ t

variable {n : ℕ}

lemma extend_right (h : x ≠ y) (a : fits p q l n x z) (b : z ≠ y) (d : z ≠ q) (r : Shape) :
    fits p q (fork l r) n x y := by
  obtain ⟨s,i,t,length,e,g,j,k,w⟩ := a
  obtain ⟨v,c,o⟩ := avoiding r q b
  refine ⟨s,i,t ++ z :: v,length,?_,g,j,k,?_⟩
  · simpa only [List.append_assoc,List.cons_append] using Strip.split e c h
  · simp [w,Ne.symm d,o]

lemma extend_left (h : x ≠ y) (a : fits p q r n z y) (b : x ≠ z) (d : z ≠ p) (l : Shape) :
    fits p q (fork l r) (deg l + 1 + n) x y := by
  obtain ⟨s,i,t,length,e,g,j,k,w⟩ := a
  obtain ⟨v,c,o⟩ := avoiding l p b
  refine ⟨v ++ z :: s,i,t,?_,?_,?_,j,k,w⟩
  · rw [List.length_append,List.length_cons,strip_len c,length]
    omega
  · simpa only [List.append_assoc,List.cons_append] using Strip.split c e h
  · simp [g,Ne.symm d,o]

lemma at_split (h : x ≠ y) (a : guardAt p q x y False False) (l r : Shape) :
    fits p q (fork l r) (deg l) x y := by
  obtain ⟨z,i,j,u,v⟩ := two_spares a
  obtain ⟨s,b,f⟩ := avoiding l p i.symm
  obtain ⟨t,c,g⟩ := avoiding r q j
  exact ⟨s,z,t,strip_len b,.split b c h,f,u,v,g⟩

/-- Two independent parity switches along the branch to gap n. -/
def flags : Shape → ℕ → Prop × Prop
  | leaf, _ => (False,False)
  | fork l r, n =>
    if n < deg l then ((flags l n).1,¬ (flags l n).2)
    else if n = deg l then (False,False)
    else (¬ (flags r (n-deg l-1)).1,(flags r (n-deg l-1)).2)

theorem schedule (T : Shape) (n : ℕ) (m : n < deg T)
    (h : p ≠ q) (e : x ≠ y)
    (a : guardAt p q x y (flags T n).1 (flags T n).2) : fits p q T n x y := by
  induction T generalizing x y n with
  | leaf => exact (Nat.not_lt_zero _ m).elim
  | fork l r il ir =>
    rw [deg] at m
    by_cases k : n < deg l
    · rw [flags,ite_eq_left k] at a
      obtain ⟨z,i,j,d,g⟩ := shift_right h a
      exact extend_right e (il _ k i.symm g) j d _
    rw [flags,ite_eq_right k] at a
    by_cases b : n = deg l
    · subst n
      rw [ite_eq_left rfl] at a
      exact at_split e a _ _
    rw [ite_eq_right b] at a
    obtain ⟨z,i,j,d,g⟩ := shift_left h a
    have w := extend_left e (ir (n-deg l-1) (by omega) j g) i.symm d l
    rwa [show deg l + 1 + (n-deg l-1) = n by omega] at w

end Canopy

end Xinghan.Plane
