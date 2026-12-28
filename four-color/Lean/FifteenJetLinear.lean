import FifteenJetRing

/-!
实际边的异或标签只需由一组轴生成。一次和二次的读数分别对一处和每一处标签可加，所以只需在轴上检查封闭条件。
-/
namespace Xinghan.Marked.Contact.Span.Reach.Tangent
open Q
variable {n : Nat}

variable {X : Type}

structure Measure (X : Type) where
  read : (X → Q) → Q
  lin : ∀ g h, read (fun t => g t + h t)=read g+read h
  shift : X → Q

def Measure.integrate (μ : Measure X) (g : X → Jet) : Jet :=
  (μ.read fun t => (g t).1, μ.read fun t => (g t).2+μ.shift t * (g t).1)

def Measure.single (μ : Measure X) (x : X → Q) := μ.integrate (fun t => jet (x t))
def Measure.two (μ : Measure X) (x y : X → Q) :=
  μ.integrate (fun t => mul (jet (x t)) (jet (y t)))

theorem integrate_add (μ : Measure X) (g h : X → Jet) :
    μ.integrate (fun t => add (g t) (h t))=add (μ.integrate g) (μ.integrate h) := by
  simp only [Measure.integrate,add,splash]
  rw [μ.lin]
  have z (t : X) := swapAdd (g t).2 (h t).2 (μ.shift t * (g t).1) (μ.shift t * (h t).1)
  simp only [z]
  rw [μ.lin]

theorem single_add (μ : Measure X) (x y : X → Q) :
    μ.single (fun t => x t+y t)=add (μ.single x) (μ.single y) := by
  simp only [Measure.single,jet_add,integrate_add]

theorem Measure.two_add (μ : Measure X) (x y z : X → Q) :
    μ.two (fun t => x t+y t) z=add (μ.two x z) (μ.two y z) := by
  simp only [two,jet_add,add_mul,integrate_add]

theorem Measure.two_swap (μ : Measure X) (x y : X → Q) :
    μ.two x y=μ.two y x := by
  simp only [two,mul_comm (jet (y _)) (jet (x _))]

inductive SpanOf (s : List (X → Q)) : (X → Q) → Prop where
  | seed (x) (h : x ∈ s) : SpanOf s x
  | plus {x y} (p : SpanOf s x) (q : SpanOf s y) : SpanOf s (fun t => x t+y t)

theorem SpanOf.zero {s : List (X → Q)} {x} (u : SpanOf s x) :
    SpanOf s (fun _ => 0) := by simpa only [doubleQ] using (plus u u)

theorem SpanOf.gated {s : List (X → Q)} {x} (u : SpanOf s x) (a k) :
    SpanOf s (fun t => col a (x t) k) := by
  unfold col;cases k.testBit a
  · exact u.zero
  · exact u

theorem extend {s : List (X → Q)} {x} (u : SpanOf s x) {P : Jet → Prop}
    (closed : ∀ i j, P i → P j → P (add i j))
    (F : (X → Q) → Jet) (lin : ∀ a b, F (fun t => a t+b t)=add (F a) (F b))
    (seed : ∀ y ∈ s, P (F y)) : P (F x) := by
  induction u with
  | seed y h => exact seed y h
  | plus _ _ a b => rw [lin];exact closed _ _ a b

theorem extend_two (μ : Measure X) {s : List (X → Q)} {x y}
    (u : SpanOf s x) (v : SpanOf s y) {P : Jet → Prop}
    (closed : ∀ i j, P i → P j → P (add i j))
    (seed : ∀ a ∈ s, ∀ b ∈ s, P (μ.two a b)) : P (μ.two x y) := by
  refine extend u closed (fun r => μ.two r y) (fun _ _ => μ.two_add _ _ _) ?_
  intro a ha
  rw [μ.two_swap]
  refine extend v closed (fun r => μ.two r a) (fun _ _ => μ.two_add _ _ _) ?_
  intro b hb
  rw [μ.two_swap]
  exact seed a ha b hb

end Xinghan.Marked.Contact.Span.Reach.Tangent
