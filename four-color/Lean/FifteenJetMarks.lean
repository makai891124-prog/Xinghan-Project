import FifteenJetResponse

/-!
把实际圆点的重复次数原样保留。平移后，每个系数先选出若干有下标的圆点，再取对应的中心读数。
-/
namespace Xinghan.Marked.Contact.Span.Reach.Tangent
open Q
variable {n : Nat}

open EndFilm

abbrev Marks (n : Nat) := List (Address n)

def toL : Marks n → List Core
  | [] => []
  | .a i::s => i::toL s
  | _::s => toL s

def toR : Marks n → List TailEdge
  | [] => []
  | .b i::s => i::toR s
  | _::s => toR s

def toH : Marks n → Tags n
  | [] => []
  | .h i j::s => (i,j)::toH s
  | _::s => toH s

theorem counts (s : Marks n) : (toL s).length+(toR s).length+(toH s).length=s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simp only [toL,toR,toH,List.length_cons] <;> omega

def center (k : EndFilm) (w : Word n) (s : Marks n) := value k w (toL s) (toR s) (toH s)

theorem same2 (k h : EndFilm) (w v : Word n) (eq : lit k=lit h) (s : Marks n) (p : s.length=2) :
    lo (center k w s)=lo (center h v s) := by
  have count := (counts s).trans p
  unfold center
  generalize toL s=l at *
  generalize toR s=r at *
  generalize toH s=u at *
  cases l with
  | nil => rw [absentL,absentL]
  | cons i l =>
    cases r with
    | nil => rw [absentR,absentR]
    | cons j r =>
      have a : l=[] ∧ r=[] ∧ u=[] := by
        simp only [List.length_cons] at count
        simp only [← List.length_eq_zero_iff];omega
      rcases a with ⟨rfl,rfl,rfl⟩
      rw [through2,through2,cross,cross,eq]

theorem same4 (w v : Word n) (s : Marks n) (p : s.length=4) :
    hi (center D w s)=hi (center D v s) := through4 _ _ _ _ _ ((counts s).trans p)

variable {Y : Type}
/-- Sum over positions, including all choices of repeated occurrences. -/
def takeSum (f : List Y → Q) : Nat → List Y → Q
  | 0, _ => f []
  | _+1, [] => 0
  | m+1, a::l => takeSum f (m+1) l + takeSum (fun r => f (a::r)) m l

theorem same_sum (l : List Y) (f g : List Y → Q) (m : Nat)
    (h : ∀ s, s.length=m → f s=g s) : takeSum f m l=takeSum g m l := by
  induction l generalizing f g m with
  | nil =>
    cases m
    · exact h [] rfl
    rfl
  | cons a t ih =>
    cases m
    · exact h [] rfl
    simp only [takeSum]
    rw [ih f g _ h]
    exact congrArg (_ + ·) (ih _ _ _ (fun s p => h (a::s) (by simp [p])))

theorem vanish_sum (l : List Y) (f : List Y → Q) (m : Nat) (h : l.length<m) :
    takeSum f m l=0 := by
  induction l generalizing f m with
  | nil => cases m <;> simp_all [takeSum]
  | cons a t ih =>
    cases m
    · omega
    simp only [List.length_cons] at h
    rw [takeSum,ih _ _ (by omega),ih _ _ (by omega),add0]

theorem whole_sum (l : List Y) (f : List Y → Q) : takeSum f l.length l=f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a t ih => rw [List.length_cons,takeSum,vanish_sum _ _ _ (by omega),ih,zero_add]

end Xinghan.Marked.Contact.Span.Reach.Tangent
