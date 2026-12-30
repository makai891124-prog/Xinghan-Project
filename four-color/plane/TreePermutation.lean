import TreeFourBlocks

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

variable {Z : Shape} {X Y : Stamp}

def tile (T : Shape) (i j : ℕ) := (printAt T i).zip (printAt T j)
def leftRow (T : Shape) := paired (LL T) (ER T)
def rightRow (T : Shape) := paired (LL T) (OR T)
def periodSize (T : Shape) := 4*(deg T+1)

lemma tile_len (T : Shape) (i j : ℕ) : (tile T i j).length = deg T + 1 := by
  rw [tile,List.length_zip,print_length,print_length,min_self]

theorem four_codes (T : Shape) :
    leftRow T = tile T 1 2 ++ tile T 1 0 ++ tile T 1 1 ++ tile T 0 0 ∧
    rightRow T = tile T 1 2 ++ tile T 1 1 ++ tile T 1 0 ++ tile T 0 0 := by
  have e (i j : ℕ) : (printAt T i).length = (printAt T j).length := by rw [print_length,print_length]
  simp only [leftRow,rightRow,tile,paired,digits,LL,ER,OR,longLeft,evenRight,oddRight,
    printAt,List.append_assoc,List.zip_append (e _ _),and_self]

lemma pair_diff (T : Shape) : leftRow T ≠ rightRow T := by
  intro e
  obtain ⟨_,g,h⟩ := four_lengths T
  have w := (paired_unique g h e).2
  change fork (fork T T) (fork T T) = fork (fork T (fork T T)) T at w
  have d := congrArg deg (Shape.fork.inj w).2
  rw [deg] at d
  omega

theorem unequal_local (T : Shape) (p q : Stamp) :
    amount (p ++ leftRow T ++ q) = 2 * amount (p ++ rightRow T ++ q) := by
  obtain ⟨_,u,v⟩ := four_lengths T
  rw [leftRow,rightRow,isolate p q u,isolate p q v,four_swap]
  ring

end Canopy

end Xinghan.Plane
