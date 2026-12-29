import FifteenListenSeal

/-!
借用 DAS 区分原语记录亮灭。对三个总量各问两种后两线差，六个二值回答恰好识别所有外部读法。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode

variable {E : Type} [DecidableEq E] {s : List E} {f : List (Star E)} {v : Star E}
variable {d c b : E → P}
variable {m n : Mode} {r j : P} {p : Star P} {ts : List (Star P)}
open DASFoundations

def query (r u : P) : Star P := (-r + -u, u, .z)
def tests (r : P) := [query r .z,query r .a]
def six := tests .z ++ tests .a ++ tests .b

def binary (q : Q) := if q=1 then Dist.hi else Dist.lo

def line (m : Mode) (p : Star P) := binary (observe3 m p)

theorem line_live (r j : P) (p : Star P) :
    line (live r j) p = .hi ↔ hit r j p := by
  simp [line,binary,shows]

theorem line_off (p : Star P) : line off p=.lo := by
  rw [line,zero_seen,binary,ite_eq_right (Ne.symm one_nz)]

theorem ask (r u q j : P) :
    line (live q j) (query r u)=.hi ↔ q=r ∧ u+j≠.z := by
  rw [line_live,hit,query]
  change -r + -u + (u+P.z)+q=.z ∧ u+ -P.z+j≠.z ↔ _
  rw [zp,assocp (-r),np,zp,addp (-r),cancelp,show -P.z=P.z from rfl,zp]

theorem member (r : P) {u : P} (h : u=.z ∨ u=.a) : query r u ∈ six := by
  cases r <;> rcases h with rfl|rfl <;> simp [six,tests]

theorem seen (r j : P) : ∃ t ∈ six, line (live r j) t=.hi := by
  by_cases h : j=.z
  · subst j
    exact ⟨query r .a,member r (.inr rfl),(ask ..).mpr ⟨rfl,by decide⟩⟩
  exact ⟨query r .z,member r (.inl rfl),(ask ..).mpr ⟨rfl,by simpa [pz] using h⟩⟩

theorem two_values {x y : P} (h : (P.z+x≠.z ↔ P.z+y≠.z))
    (w : (P.a+x≠.z ↔ P.a+y≠.z)) : x=y := by
  revert h w
  cases x <;> cases y <;> decide

theorem identified (h : ∀ t ∈ six, line m t=line n t) : m=n := by
  cases m with
  | off =>
    cases n with
    | off => rfl
    | live r j =>
      obtain ⟨t,a,b⟩ := seen r j
      rw [← h t a,line_off] at b
      cases b
  | live r j =>
    obtain ⟨t,a,b⟩ := seen r j
    cases n with
    | off => rw [h t a,line_off] at b; cases b
    | live u k =>
      have e : r=u := by
        have l := ((line_live _ _ _).mp b).1
        rw [h t a] at b
        have w := ((line_live _ _ _).mp b).1
        exact cancels ((addp _ _).trans l) ((addp _ _).trans w)
      subst u
      have eq (x : P) (m : x=.z ∨ x=.a) : x+j≠.z ↔ x+k≠.z := by
        have v := h (query r x) (member r m)
        have z : (line (live r j) (query r x)=.hi ↔ line (live r k) (query r x)=.hi) :=
          by rw [v]
        simpa only [ask,true_and] using z
      rw [two_values (eq .z (.inl rfl)) (eq .a (.inr rfl))]

theorem sealed_iff (a : Patch s f v) :
    (∀ t, testAt s f v d t = testAt s f v b t) ↔ summary s f v d=summary s f v b := by
  constructor
  · intro h
    apply identified
    intro t _
    simp only [line,← real3 a,h t]
  intro e t
  rw [real3 a,real3 a,e]

end Xinghan.Marked.Listen
