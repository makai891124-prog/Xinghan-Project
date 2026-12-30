import AllClocks

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Shadow (Seat Ink)
open Shadow.Seat
variable {S : Finset V} {x : V}
open Shadow (Word atSeat)
variable {w : Word} {A : Reduction.Graph V} {y : Seat → V} {f : V → Boundary.Color}

def CleanRim (w : Word) := ∀ i, w i ≠ w (Shadow.next i)

def Vacancy (w : Word) := ∃ b : Boundary.Color, ∀ i, w i ≠ b

def viewAt (w : Word) (o : Seat) : Word := w ∘ atSeat o

def addFive (m : Seat → ℕ) : ℕ := m p + m q + m r + m s + m t

def twins (w : Word) : ℕ := addFive (fun i => if Shadow.Merge w i then 1 else 0)

def openBit (w : Word) : ℕ := if Vacancy w then 1 else 0

lemma wheel_clean (k : Fixed.Wheel A x y) (h : Fixed.Good A x f) : CleanRim (f ∘ y) :=
  fun i => h _ _ (k.edge i)

lemma view_clean (h : CleanRim w) (o : Seat) : CleanRim (viewAt w o) := by
  intro i
  simpa only [viewAt,comp_apply,Shadow.next_at] using h (atSeat o i)

lemma sum_view (m : Seat → ℕ) (o : Seat) : addFive (m ∘ atSeat o) = addFive m := by
  cases o <;> simp only [addFive,comp_apply,atSeat,Shadow.next] <;> omega

lemma vacancy_view (w : Word) (o : Seat) : Vacancy (viewAt w o) ↔ Vacancy w := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b,fun i => by simpa only [viewAt,comp_apply,Shadow.redo] using h (atSeat (Shadow.back o) i)⟩
  · rintro ⟨b,h⟩
    exact ⟨b,fun i => h (atSeat o i)⟩

lemma twins_view (w : Word) (o : Seat) : twins (viewAt w o) = twins w := by
  unfold twins
  conv => rhs; rw [← sum_view _ o]
  congr 1
  funext i
  simp only [Shadow.Merge,viewAt,comp_apply,Shadow.next_at]
  by_cases e : w (atSeat o i) = w (atSeat o (Shadow.next (Shadow.next i))) <;>
    simp only [e,ite_true,ite_false]

lemma three_rim {a b c : Boundary.Color}
    (h : ∀ i, w i = a ∨ w i = b ∨ w i = c) : Vacancy w := by
  let U : Finset Boundary.Color := {a,b,c}
  have n : U.card ≤ 3 := by
    have z := Finset.card_insert_le a ({b,c} : Finset Boundary.Color)
    have t := Finset.card_insert_le b ({c} : Finset Boundary.Color)
    rw [Finset.card_singleton] at t
    unfold U
    omega
  obtain ⟨d,_,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt n (by decide : 3 < (Finset.univ : Finset Boundary.Color).card))
  refine ⟨d,fun i e => out ?_⟩
  rw [←e]
  simpa only [U,Finset.mem_insert,Finset.mem_singleton] using h i

lemma vacancy_twin (h : CleanRim w) (m : w p = w r) :
    Vacancy w ↔ w q = w s ∨ w t = w q := by
  constructor
  · rintro ⟨b,no⟩
    by_contra none
    obtain ⟨l,z⟩ := not_or.mp none
    have u : Kempe.Distinct w p q s t :=
      ⟨h p,fun e => h r (m.symm.trans e),(h t).symm,l,Ne.symm z,h s⟩
    rcases u.covers b with e|e|e|e
    · exact no p e.symm
    · exact no q e.symm
    · exact no s e.symm
    · exact no t e.symm
  · rintro (e|e)
    · apply three_rim (a:=w p) (b:=w q) (c:=w t)
      intro i
      cases i <;> simp [e,m]
    · apply three_rim (a:=w p) (b:=w s) (c:=w t)
      intro i
      cases i <;> simp [e,m]

theorem twin_first (h : CleanRim w) (m : w p = w r) : twins w = 1 + openBit w := by
  have rd : w r ≠ w t := fun e => h t (e.symm.trans m.symm)
  have sep : w s ≠ w t := h s
  unfold twins openBit
  simp only [addFive,Shadow.Merge,Shadow.next,m,rd,show w s ≠ w r from (h r).symm,
    ite_true,ite_false,vacancy_twin h m]
  by_cases e : w q = w s
  · simp [e,Ne.symm sep]
  · by_cases a : w t = w q
    · simp [a,e]
    · simp [e,a]

theorem twin_formula (k : Fixed.Wheel A x y) (h : Fixed.Good A x f) :
    twins (f ∘ y) = 1 + openBit (f ∘ y) := by
  obtain ⟨i,hi⟩ := Fixed.has_merge k h
  have rep : viewAt (f ∘ y) i p = viewAt (f ∘ y) i r := hi
  have e := twin_first (view_clean (wheel_clean k h) i) rep
  rwa [twins_view,openBit,vacancy_view] at e

end Xinghan.Plane
