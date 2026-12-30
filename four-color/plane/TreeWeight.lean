import TreeFactor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {p q e f : List (ℕ × ℕ)} {D : ℕ}

def printed (p : List (ℕ × ℕ)) (q : Shape × Shape) :=
  deg q.1 = deg q.2 ∧ paired q.1 q.2 = p

/-- The fixed-root multiplicity of a printed pair. Invalid strings count zero. -/
def amount (p : List (ℕ × ℕ)) : ℕ :=
  if e : ∃ q, printed p q then ways e.choose.1 e.choose.2 else 0

lemma print_weight (j : deg T = deg U) : amount (paired T U) = ways T U := by
  have f : ∃ q, printed (paired T U) q := ⟨(T,U),j,rfl⟩
  rw [amount,dite_eq_left f]
  obtain ⟨g,h⟩ := paired_unique f.choose_spec.1 j f.choose_spec.2
  rw [g,h]

lemma found_print (d : amount p ≠ 0) : ∃ T U, deg T = deg U ∧ paired T U = p := by
  rw [amount] at d
  split at d
  · rename_i e
    obtain ⟨⟨T,U⟩,h⟩ := e
    exact ⟨T,U,h⟩
  contradiction

theorem amount_iff : 0 < amount p ↔ viable p := by
  constructor
  · intro h
    obtain ⟨T,U,g,rfl⟩ := found_print (Nat.ne_of_gt h)
    rw [print_weight g] at h
    exact ⟨_,_,g,ways_positive.mp h,rfl⟩
  rintro ⟨T,U,g,k,rfl⟩
  rw [print_weight g]
  exact ways_positive.mpr k

lemma pair_equal (a : p.map Prod.fst = q.map Prod.fst)
    (b : p.map Prod.snd = q.map Prod.snd) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons e p ih =>
    cases q with
    | nil => simp at a
    | cons f q =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at a b
      exact congrArg₂ List.cons (Prod.ext a.1 b.1) (ih a.2 b.2)

lemma as_pair (g : deg T = deg U) (h : deg A = deg B)
    (m : digits T = p.map Prod.fst ++ digits A ++ q.map Prod.fst)
    (n : digits U = p.map Prod.snd ++ digits B ++ q.map Prod.snd) :
    paired T U = p ++ paired A B ++ q := by
  apply pair_equal
  · rw [(two_projections g).1,List.map_append,List.map_append,(two_projections h).1,m]
  rw [(two_projections g).2,List.map_append,List.map_append,(two_projections h).2,n]

end Canopy

end Xinghan.Plane
