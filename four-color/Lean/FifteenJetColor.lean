import FifteenJetNets

/-!
不只区分 C 和 S。三类任意两种不同历史的相容配色也不能共用。以第 5、18、30 号边读出左端，再由每段的第四个偏移读出中段。
-/
namespace Xinghan.Marked.Contact.Span.Reach.Tangent
open Q
variable {n : Nat}

open EndFilm
abbrev Full (n : Nat) := EndFilm × Word n
abbrev Coloring (n : Nat) := Address n → Q

def fits (x : Full n) (g : Coloring n) :=
  (∃ p q, compatible (lf x.1 p q) ∧ ∀ i, g (.a i)=atLeft x.1 p q i) ∧
  (∃ u v z r, compatible (rf u v z r) ∧
    ∀ j, g (.b j)=atRight u v z r j*atRight u v z r j) ∧
  (∀ i e, g (.h i e)=output (x.2 i) e)

def reveal (x : Full n) : Coloring n
  | .a i => namedL x.1 i
  | .b j => namedR j
  | .h i e => output (x.2 i) e

theorem fitted (x : Full n) : fits x (reveal x) :=
  ⟨⟨_,_,chooseL_good _,fun _ => rfl⟩,
   ⟨_,_,_,_,chooseR_good,fun _ => rfl⟩,fun _ _ => rfl⟩

def who (p q r : Q) : EndFilm :=
  if p=1 then S else if q=r then D else C

theorem recover_left (k p q) (good : compatible (lf k p q)) :
    who (atLeft k p q 5) (atLeft k p q 18) (atLeft k p q 30)=k := by
  cases k with
  | D =>
    have a : atLeft D p q 5=b := by
      rw [atLeft,Reach.read_left,show lmask D 5=2 from rfl]
      simp [col,Nat.testBit,b]
    have d : atLeft D p q 18=atLeft D p q 30 := by rfl
    rw [a,d,who,ite_eq_right (show b≠1 by decide),ite_eq_left rfl]
  | C =>
    have a : atLeft C p q 5=b := core_bit false p q good
    have d : atLeft C p q 18≠atLeft C p q 30 := by
      rw [atLeft,atLeft,Reach.read_left,Reach.read_left,show lmask C 18=8 from rfl,show lmask C 30=13 from rfl]
      simp [col,Nat.testBit]
      have u : 1+p≠0 := by intro h;exact good (by simp [lf,h])
      intro h
      apply u
      simpa [assocQ] using congrArg (fun x => x+q) h.symm
    rw [a,who,ite_eq_right (show b≠1 by decide),ite_eq_right d]
  | S =>
    have a : atLeft S p q 5=1 := core_bit true p q good
    rw [a,who,ite_eq_left rfl]

def recover (g : Coloring n) : Full n :=
  (who (g (.a 5)) (g (.a 18)) (g (.a 30)),fun i => decide (g (.h i 4)=1))

theorem identifies {x : Full n} {g} (p : fits x g) : recover g=x := by
  obtain ⟨⟨p,q,a,h⟩,_,e⟩ := p
  apply Prod.ext
  · simp only [recover,h,recover_left _ _ _ a]
  funext i
  simp only [recover,e,position]
  cases x.2 i <;> rfl

theorem unique_past {x y : Full n} {g}
    (a : fits x g) (d : fits y g) : x=y := (identifies a).symm.trans (identifies d)

theorem from_five (x : Full n) (i : Fin n) :
    fits x (reveal (decode5 i (allAnswers x))) := by
  obtain ⟨k,w⟩ := x
  unfold allAnswers;rw [five_reads];exact fitted _


variable {X : Type} {t cap : Nat} {C : X → Prop} {model : X → Full n}

inductive Paints (model : X → Full n) (cap : Nat) : Nat → (X → Prop) → Prop where
  | endHere {t : Nat} {C : X → Prop}
      (a : ∃ g, ∀ x, C x → fits (model x) g) : Paints model cap t C
  | ask {t : Nat} {C : X → Prop} (q : Marks n) (cost : q.length≤cap)
      (go : ∀ z, Paints model cap t (fun x => C x ∧ allAnswers (model x) q=z)) :
      Paints model cap (t+1) C

theorem same_goal (inj : ∀ x y, model x=model y → x=y) :
    Paints model cap t C ↔ Solves (fun x => allAnswers (model x)) cap t C := by
  constructor
  · intro tree
    induction tree with
    | endHere a =>
      obtain ⟨g,h⟩ := a
      exact .endHere fun x y u v => inj x y (unique_past (h x u) (h y v))
    | ask q h _ ih => exact .ask q h ih
  intro tree
  induction tree with
  | @endHere t C good =>
    apply Paints.endHere
    by_cases h : ∃ x, C x
    · obtain ⟨x,hx⟩ := h
      exact ⟨reveal (model x),fun y hy => by rw [good y x hy hx]; exact fitted _⟩
    exact ⟨fun _ => 0,fun x u => (h ⟨x,u⟩).elim⟩
  | ask q h _ ih => exact .ask q h ih

def cs (s : State n) : Full n := (typeOf s.1,s.2)

theorem cs_inj (x y : State n) (h : cs x=cs y) : x=y := by
  apply Prod.ext
  · have e : typeOf x.1=typeOf y.1 := congrArg Prod.fst h
    revert e
    cases x.1 <;> cases y.1 <;> intro e <;> first | rfl | cases e
  exact congrArg (fun z : Full n => z.2) h

theorem four_color_bound (n : Nat) :
    Paints (cs (n:=n)) 4 (n+1) (fun _ => True) ∧
    ∀ t, Paints (cs (n:=n)) 4 t (fun _ => True) → n+1≤t :=
  ⟨(same_goal cs_inj).mpr (four_enough n),fun _ u => four_min ((same_goal cs_inj).mp u)⟩

theorem five_color_bound (i : Fin n) :
    Paints (id : Full n → Full n) 5 n (fun _ => True) ∧
    ∀ t, Paints (id : Full n → Full n) 5 t (fun _ => True) → n≤t :=
  ⟨(same_goal (fun _ _ p => p)).mpr (five_enough i),
   fun _ u => five_min ((same_goal (fun _ _ p => p)).mp u)⟩

end Xinghan.Marked.Contact.Span.Reach.Tangent
