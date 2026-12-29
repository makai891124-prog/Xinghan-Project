import FifteenPortsExpand

/-!
递归程序只有图、可用端口与点表三个输入。它使用投影和频率平移而无需先读一份着色。最坏情形仍可访问全部二元分支。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}

variable [DecidableEq E]

def check (f : List (Star E)) (d : E → P) := parity (names f) f d

theorem check_eq (f : List (Star E)) (d : E → P) : check f d=score f d := by
  rw [check,parity_eq _ (names_nodup f) _ (names_cover f)]
  rfl

def search (f : List (Star E)) : List (Pair E) → (E → P) → List Bool
  | [],_ => []
  | g::l,d =>
    let b := bump g.left g.power d
    let t := search f l b
    if check f (mark l t b)≠0 then false::t
    else true::search f l (bump g.right g.power d)

theorem long (f : List (Star E)) (l : List (Pair E)) (d : E → P) :
    (search f l d).length=l.length := by
  induction l generalizing d with
  | nil => rfl
  | cons g l ih => rw [search];dsimp only;split <;> simp [ih]

theorem gets (h : emits f l d) : score f (mark l (search f l d) d)≠0 := by
  induction l generalizing d with
  | nil =>
    obtain ⟨t,b,w⟩ := h
    obtain rfl := List.eq_nil_of_length_eq_zero b
    exact w
  | cons g l ih =>
    rw [search]
    dsimp only
    split
    next z =>
      rw [check_eq] at z
      exact z
    next z =>
      rw [check_eq] at z
      obtain ⟨t,b,w⟩ := h
      cases t with
      | nil => simp at b
      | cons h t =>
        simp only [List.length_cons,Nat.succ.injEq] at b
        cases h with
        | false =>
          exact (z (ih (d:=bump g.left g.power d) ⟨t,b,w⟩)).elim
        | true =>
          exact ih (d:=bump g.right g.power d) ⟨t,b,w⟩

def pick (f : List (Star E)) (l : List (Pair E)) :=
  mark l (search f l bare) bare

theorem marked (v : ok f l) : mass (names f) (pick f l)≤price l := by
  simpa only [mass_zero,Nat.zero_add,pick] using bound v (search f l bare) bare

theorem unit (h : score f d≠0) : score f d=1 :=
  (bit_ne (Z_bit _ (names_nodup f) _ (names_cover f) d)).mp h

theorem colorable (h : score f d≠0) : ∃ x,Proper f x :=
  (marked_iff _ (names_nodup f) _ (names_cover f)).mp ⟨d,h⟩

theorem sufficient (m : e∈edges f) (v : ok f l) (z : glue l=.z)
    (p : Proper f x) (u : Isolates f l x) :
    score f (pick f l)=1 ∧ mass (names f) (pick f l)≤price l :=
  ⟨unit (gets (exists_mark m v p u z)),marked v⟩

theorem solves (m : e∈edges f) (v : ok f l) (z : glue l=.z)
    (u : Separates f l) :
    (check f (pick f l)=1 ↔ ∃ x,Proper f x) ∧ mass (names f) (pick f l)≤price l := by
  rw [check_eq]
  refine ⟨⟨fun h => colorable (by rw [h]; exact one_nz),?_⟩,marked v⟩
  rintro ⟨x,p⟩
  exact (sufficient m v z p (u x p)).1

end Xinghan.Marked.Ports
