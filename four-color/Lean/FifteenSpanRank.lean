import FifteenSpanGraph

/-!
二元矩阵恰好四秩。四列足以还原每一行、两份相容记录和所有两点读数。这里分别证明四行线性无关，以及它们张成所有行。
-/
namespace Xinghan.Marked.Contact.Span
open Q

open Edge
variable {n : Nat}

/-- Four entries of a row. Ordered as edges 4,0,18,27. -/
abbrev Four := Bool × Bool × Bool × Bool

def key4 (x : Pair) : Four := (j x (core 4),j x (core 0),j x (core 18),j x (core 27))

def unkey (u : Four) : Pair :=
  let (a,b,c,d) := u
  (xy (c ^^ b ^^ a) (d ^^ a ^^ b), xy (c ^^ b) (d ^^ a))

theorem from_key (x : Pair) : unkey (key4 x)=x := by
  rcases x with ⟨_|(_|_|_),_|(_|_|_)⟩ <;> rfl

theorem all_keys (u : Four) : key4 (unkey u) = u := by
  obtain ⟨a,b,c,d⟩ := u
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def read4 (w : Word n) (e : Edge n) : Four :=
  (table w e (central 4),table w e (central 0),table w e (central 18),table w e (central 27))

theorem both4 (w : Word n) (e : Edge n) : unkey (read4 w e) = cast w e := from_key _

theorem answer4 (w : Word n) (e f : Edge n) :
    j (unkey (read4 w e)) (unkey (read4 w f)) = table w e f := by
  rw [both4,both4];rfl

def vec (a : Bool) (x : Pair) : Pair := if a then x else (0,0)

def fourTerm (u : Four) : Pair :=
  let (a,b,c,d) := u
  sumPair (sumPair (vec a (core 4)) (vec b (core 0)))
    (sumPair (vec c (core 18)) (vec d (core 27)))

theorem gram (a b c d : Bool) :
    key4 (fourTerm (a,b,c,d)) = (c,d,a ^^ c,b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def rep4 (x : Pair) : Four :=
  let (a,b,c,d) := key4 x
  (c ^^ a,d ^^ b,a,b)

theorem unique_coeffs (u : Four) : rep4 (fourTerm u)=u := by
  obtain ⟨a,b,c,d⟩ := u
  unfold rep4;rw [gram];simp

theorem span4 (x : Pair) : fourTerm (rep4 x)=x := by
  have h : Function.Injective key4 := Function.LeftInverse.injective from_key
  apply h
  unfold rep4
  generalize key4 x = k
  obtain ⟨a,b,c,d⟩ := k
  simp only [gram];simp

def xor4 (u v : Four) : Bool :=
  let (a,b,c,d) := u
  let (x,y,z,t) := v
  ((a && x) ^^ (b && y)) ^^ ((c && z) ^^ (d && t))

theorem form (u : Four) (x : Pair) :
    j (fourTerm u) x = xor4 u (key4 x) := by
  have bit (d : Bool) (y : Pair) : j (vec d y) x=(d && j x y) := by
    cases d
    · simp [vec,j,echo,Ne.symm one_nz]
    simp [vec,symmetric y x]
  obtain ⟨a,b,c,d⟩ := u
  simp only [fourTerm,left_add,bit,key4,xor4]

theorem all_rows (w : Word n) (e f : Edge n) :
    table w e f = xor4 (rep4 (cast w e)) (read4 w f) := by
  change j _ _ = xor4 _ (key4 _)
  rw [← form,span4]

theorem independent (w : Word n) (u : Four)
    (h : ∀ f, xor4 u (read4 w f) = false) : u=(false,false,false,false) := by
  have k : key4 (fourTerm u)=(false,false,false,false) :=
    Prod.ext ((form u (core 4)).trans (h (central 4))) (Prod.ext
      ((form u (core 0)).trans (h (central 0))) (Prod.ext
      ((form u (core 18)).trans (h (central 18)))
      ((form u (core 27)).trans (h (central 27)))))
  have p := unique_coeffs u
  rw [← p,rep4,k]
  rfl

end Xinghan.Marked.Contact.Span
