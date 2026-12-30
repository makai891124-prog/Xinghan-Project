import TreeBarrier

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

variable {Z : Shape} {a₁ a₂ a₃ a₄ : Shape} {u v X Y : Stamp}

def longLeft (A B C D : Shape) := fork A (fork B (fork C D))
def evenRight (A B C D : Shape) := fork (fork A B) (fork C D)
def oddRight (A B C D : Shape) := fork (fork A (fork B C)) D

def LL (T : Shape) := longLeft T T T T
def ER (T : Shape) := evenRight T T T T
def OR (T : Shape) := oddRight T T T T

lemma four_lengths (T : Shape) :
    deg (LL T)+1 = 4*(deg T+1) ∧ deg (LL T) = deg (ER T) ∧ deg (LL T) = deg (OR T) := by
  simp only [LL,ER,OR,longLeft,evenRight,oddRight,deg]
  omega

lemma small_four :
    ways (LL leaf) (ER leaf) = 4 ∧ ways (LL leaf) (OR leaf) = 2 := by
  decide

theorem four_swap (T : Shape) : ways (LL T) (ER T) = 2 * ways (LL T) (OR T) := by
  have x0 := factor_ways (A:=T) (B:=T) (P:=before empty (fork T (fork T T)))
    (Q:=before (before empty T) (fork T T)) rfl rfl
  have x1 := factor_ways (A:=T) (B:=T) (P:=after leaf (before empty (fork T T)))
    (Q:=before (after leaf empty) (fork T T)) rfl rfl
  have x2 := factor_ways (A:=T) (B:=T) (P:=after leaf (after leaf (before empty T)))
    (Q:=after (fork leaf leaf) (before empty T)) rfl rfl
  have x3 := factor_ways (A:=T) (B:=T) (P:=after leaf (after leaf (after leaf empty)))
    (Q:=after (fork leaf leaf) (after leaf empty)) rfl rfl
  have y0 := factor_ways (A:=T) (B:=T) (P:=before empty (fork T (fork T T)))
    (Q:=before (before empty (fork T T)) T) rfl rfl
  have y1 := factor_ways (A:=T) (B:=T) (P:=after leaf (before empty (fork T T)))
    (Q:=before (after leaf (before empty T)) T) rfl rfl
  have y2 := factor_ways (A:=T) (B:=T) (P:=after leaf (after leaf (before empty T)))
    (Q:=before (after leaf (after leaf empty)) T) rfl rfl
  have y3 := factor_ways (A:=T) (B:=T) (P:=after leaf (after leaf (after leaf empty)))
    (Q:=after (fork leaf (fork leaf leaf)) empty) rfl rfl
  obtain ⟨h,g⟩ := small_four
  simp only [LL,ER,OR,longLeft,evenRight,oddRight,fit] at *
  rw [x0,x1,x2,x3,y0,y1,y2,y3,h,g]
  ring

end Canopy

end Xinghan.Plane
