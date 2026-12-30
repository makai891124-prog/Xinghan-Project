import TreeWeight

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

lemma print_socket (h : deg A = deg B) (b : amount (p ++ paired A B ++ q) ≠ 0) :
    ∃ P Q, earlier P = earlier Q ∧ ∀ (L M : Shape), deg L = deg M →
      amount (p ++ paired L M ++ q) = ways (fit P L) (fit Q M) := by
  obtain ⟨T,U,g,e⟩ := found_print b
  have m := (two_projections g).1
  have k := (two_projections g).2
  rw [e,List.map_append,List.map_append,(two_projections h).1] at m
  rw [e,List.map_append,List.map_append,(two_projections h).2] at k
  obtain ⟨P,i,c,v⟩ := locate m.symm
  obtain ⟨Q,j,d,w⟩ := locate k.symm
  rw [List.length_map] at c d
  refine ⟨P,Q,c.trans d.symm,?_⟩
  intro L M t
  have r : deg (fit P L) = deg (fit Q M) := by
    rw [←i,←j,fit_deg P A,fit_deg Q B] at g
    rw [fit_deg P L,fit_deg Q M]
    omega
  rw [←as_pair r t (v L) (w M),print_weight r]

theorem isolate (p q : List (ℕ × ℕ)) (h : deg A = deg B) :
    amount (p ++ paired A B ++ q) =
    amount (p ++ paired leaf leaf ++ q) * ways A B := by
  by_cases r : amount (p ++ paired A B ++ q) = 0
  · by_cases t : amount (p ++ paired leaf leaf ++ q) = 0
    · rw [r,t,zero_mul]
    obtain ⟨P,Q,u,v⟩ := print_socket rfl t
    rw [v _ _ h,v leaf leaf rfl,factor_ways u h]
  obtain ⟨P,Q,u,v⟩ := print_socket h r
  rw [v _ _ h,v leaf leaf rfl,factor_ways u h]

def tripleL := fork (fork leaf leaf) leaf
def tripleR := fork leaf (fork leaf leaf)

lemma same_ways (T : Shape) : ways T T = 2^deg T := by
  rw [ways,atRoot,Finset.inter_self,report_count]

lemma triple_ways : ways tripleL tripleR = 2 := by
  decide

def highBlock := paired tripleL tripleL
def lowBlock := paired tripleL tripleR

theorem twice_local (p q : List (ℕ × ℕ)) :
    amount (p ++ highBlock ++ q) = 2 * amount (p ++ lowBlock ++ q) := by
  rw [highBlock,lowBlock,isolate _ _ (show deg tripleL = deg tripleL from rfl),
    isolate _ _ (show deg tripleL = deg tripleR from rfl),same_ways,triple_ways]
  rw [show deg tripleL = 2 from rfl]
  omega

end Canopy

end Xinghan.Plane
