import FifteenSpanCover
import FifteenSpanFixed

/-!
三臂共同给出门的类型。若能把每段的两种值忠实复制到两条旧臂，就能读到常数、相等或两个对角值的逻辑或。保留第零位作为参照。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

variable {E : Type}

/-- The three surviving arm readings after opening a star. -/
structure Corner (M : Matrix E) (p q r : E) : Prop where
  pair : M p q = M r r
  back : M q p = M r r
  even : M r r = (M p p ^^ M q q)

def selectArm (p q : E) (b : Bool) := if b then q else p

/-- The table on two reused arms. This calculation only needs the local
    corner equations. It applies to any closed two-dot core with these laws. -/
theorem ports {M : Matrix E} {p q r} (g : Corner M p q r) (x y : Bool) :
    M (selectArm p q x) (selectArm p q y) =
      if x=y then (if x then M q q else M p p) else (M p p ^^ M q q) := by
  cases x <;> cases y <;> simp [selectArm,g.pair,g.back,g.even]

theorem equality_gate {M : Matrix E} {p q r} (g : Corner M p q r)
    (a : M p p=true) (b : M q q=true) (x y : Bool) :
    M (selectArm p q x) (selectArm p q y) = !(x ^^ y) := by
  rw [ports g,a,b]
  cases x <;> cases y <;> rfl

theorem silent_gate {M : Matrix E} {p q r} (g : Corner M p q r)
    (a : M p p=false) (b : M q q=false) (x y : Bool) :
    M (selectArm p q x) (selectArm p q y)=false := by
  rw [ports g,a,b]
  cases x <;> cases y <;> rfl

theorem mixed_gate {M : Matrix E} {p q r} (g : Corner M p q r)
    (a : M p p≠M q q) (x y : Bool) :
    M (selectArm p q x) (selectArm p q y) =
      (M (selectArm p q x) (selectArm p q x) || M (selectArm p q y) (selectArm p q y)) := by
  rw [ports g,ports g,ports g]
  generalize M p p=u at *
  generalize M q q=v at *
  cases x <;> cases y <;> cases u <;> cases v <;> first | rfl | contradiction

/-- With a bright diagonal, one of the two corners adjoining it is bright. -/
theorem has_mate {M : Matrix E} {p q r} (g : Corner M p q r)
    (h : M p p=true) : M q q=true ∨ M r r=true := by
  rw [g.even,h]; cases M q q <;> simp

/- A letter is read against position zero when either endpoint is fixed. -/
variable {n : Nat}
def wire (w : Word n) (i : Nat) :=
  if h : 0<i ∧ i≤n then w ⟨i-1,by omega⟩ else false

theorem wire_zero (w : Word n) : wire w 0=false := by simp [wire]
theorem wire_letter (w : Word n) (i : Fin n) : wire w (i.val+1)=w i := by
  simp [wire,show i.val+1≤n by omega]

theorem wire_ext {x y : Word n} (h : ∀ i, i ≤ n → wire x i = wire y i) : x=y := by
  funext i
  rw [← wire_letter x i,← wire_letter y i,h _ (by omega)]

abbrev Link := Nat × Nat
def ask (w : Word n) (q : Link) := wire w q.1 ^^ wire w q.2

theorem local_read (w : Word n) (i : Fin n) : ask w (0,i.val+1)=w i := by
  simp [ask,wire_zero,wire_letter]

theorem state_sub {x y : Word n} {i j}
    (t : ask x (i,j)=ask y (i,j)) :
    (wire x i ^^ wire y i)=(wire x j ^^ wire y j) := by
  simp only [ask] at t
  generalize wire x i=a at *
  generalize wire x j=b at *
  generalize wire y i=c at *
  generalize wire y j=d at *
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction

end Xinghan.Marked.Contact.Span.Echo
