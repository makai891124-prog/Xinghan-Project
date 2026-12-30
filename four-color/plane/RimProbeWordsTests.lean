import RimProbeWordsWidth

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {n : ℕ} {a b c : Hue} {u : List Hue} {P S : List Hue → Prop}

def finalTwo (l : List Hue) := l.length = 2 ∧ cleanLoop l
def finalThree (l : List Hue) := l.length = 3 ∧ cleanLoop l

def turnEar (P : List Hue → Prop) (l : List Hue) :=
  ∃ a b u, l = b :: (u ++ [a]) ∧ P (a :: b :: u)

def zeroEar (P : List Hue → Prop) (l : List Hue) :=
  ∃ a c u, l = a :: c :: a :: u ∧ a ≠ c ∧ P (a :: u)

def oneEar (P : List Hue → Prop) (l : List Hue) :=
  ∃ a b c u, l = a :: c :: b :: u ∧ a ≠ c ∧ c ≠ b ∧ P (a :: b :: u)

/-- Read the operations backwards. The test specifies positions,
    and one word must realize the entire sequence. -/
inductive EarTest : ℕ → (List Hue → Prop) → Prop
  | two : EarTest 2 finalTwo
  | three : EarTest 3 finalThree
  | turn {n : ℕ} {P : List Hue → Prop} : EarTest n P → EarTest n (turnEar P)
  | zero {n : ℕ} {P : List Hue → Prop} : EarTest n P → EarTest (n+2) (zeroEar P)
  | one {n : ℕ} {P : List Hue → Prop} : 3 ≤ n → EarTest n P → EarTest (n+1) (oneEar P)

def earPass (n : ℕ) (S : List Hue → Prop) :=
  ∀ P, EarTest n P → ∃ l, S l ∧ P l

def fourWords (l : List Hue) := cleanLoop l ∧ ∀ c, c ∈ l

lemma wideWord.two_heads (e : wideWord n u) : ∃ a b t, u = a :: b :: t := by
  have h := e.2.2.1
  match u with
  | [] => simp at h
  | [a] => simp at h
  | a :: b :: t => exact ⟨a,b,t,rfl⟩

lemma wideWord.zero (e : wideWord n (a :: b :: u)) :
    ∃ c, a ≠ c ∧ wideWord (n+2) (a :: c :: a :: b :: u) := by
  obtain ⟨c,d,f,_,s⟩ := e.2.2.add (a:=a) (b:=a) (by simp) (by simp)
  refine ⟨c,d,?_,List.isChain_cons_cons.mpr ⟨d,List.isChain_cons_cons.mpr ⟨f,e.2.1⟩⟩,?_⟩
  · simp only [List.length_cons] at *
    have m := e.1
    simp only [List.length_cons] at m
    omega
  simpa [Finset.insert_comm] using s

lemma wideWord.one (e : wideWord n (a :: b :: u)) :
    ∃ c, a ≠ c ∧ c ≠ b ∧ wideWord (n+1) (a :: c :: b :: u) := by
  obtain ⟨c,d,f,s,_⟩ := e.2.2.add (a:=a) (b:=b) (by simp) (by simp)
  have y := (List.isChain_cons_cons.mp e.2.1).2
  refine ⟨c,d,f,?_,List.isChain_cons_cons.mpr ⟨d,List.isChain_cons_cons.mpr ⟨f,y⟩⟩,?_⟩
  · have m := e.1
    simp only [List.length_cons] at m ⊢
    omega
  simpa [Finset.insert_comm] using s
theorem EarTest.wide (h : EarTest n P) : ∃ l, wideWord n l ∧ P l := by
  induction h with
  | two =>
    have w : wideWord 2 [q0,q1] := by unfold wideWord cleanLoop wideEnough; decide
    exact ⟨_,w,w.1,w.2.1⟩
  | three =>
    have w : wideWord 3 [q0,q1,q2] := by unfold wideWord cleanLoop wideEnough; decide
    exact ⟨_,w,w.1,w.2.1⟩
  | turn _ ih =>
    obtain ⟨l,e,w⟩ := ih
    obtain ⟨a,b,u,rfl⟩ := e.two_heads
    exact ⟨_,e.rotate,a,b,u,rfl,w⟩
  | zero _ ih =>
    obtain ⟨l,e,w⟩ := ih
    obtain ⟨a,b,u,rfl⟩ := e.two_heads
    obtain ⟨c,d,r⟩ := e.zero
    exact ⟨_,r,a,c,b::u,rfl,d,w⟩
  | one _ _ ih =>
    obtain ⟨l,e,w⟩ := ih
    obtain ⟨a,b,u,rfl⟩ := e.two_heads
    obtain ⟨c,d,f,r⟩ := e.one
    exact ⟨_,r,a,b,c,u,rfl,d,f,w⟩
end Frontier

end Xinghan.Plane
