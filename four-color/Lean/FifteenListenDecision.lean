import FifteenListenLower

/-!
无论是否根据回答临时改问，都在全灭路径上至少问六次，若每次从无点接线出发另付点数，合计还至少需要九点。六份固定接线标记同时达到两个下界。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode

variable {E : Type} [DecidableEq E] {s : List E} {f : List (Star E)} {v : Star E}
variable {d c b : E → P}
variable {m n : Mode} {r j : P} {p : Star P} {ts : List (Star P)}
open DASFoundations

theorem partition (ts : List (Star P)) :
    (group .z ts).length + (group .a ts).length + (group .b ts).length = ts.length ∧
    bill (group .z ts) + bill (group .a ts) + bill (group .b ts) = bill ts := by
  induction ts with
  | nil => simp [group,bill]
  | cons h l ih =>
    have u (r : P) : group r (h::l) =
        if bucket h=r then h :: group r l else group r l := by simp [group,List.filter_cons]
    have w (t) : bill (h::t) = Triple.cost h + bill t := by simp [bill]
    cases e : bucket h <;> simp [u,e,w] <;> omega

theorem lower (a : Paid ts) : 6≤ts.length ∧ 9≤bill ts := by
  have z := group_bill a .z
  have m := group_bill a .a
  have n := group_bill a .b
  have t := partition ts
  have h : joint .z=3 := rfl
  have k : joint .a=4 := rfl
  have u : joint .b=2 := rfl
  omega

inductive Plan where
  | done (m : Mode)
  | readAt (q : Star P) (no yes : Plan)

def decode (m : Mode) : Plan → Mode
  | .done i => i
  | .readAt t no yes =>
     match line m t with
     | .lo => decode m no
     | .hi => decode m yes

def quiet : Plan → List (Star P)
  | .done _ => []
  | .readAt t no _ => t :: quiet no

theorem silent (p : Plan) (a : ∀ t ∈ quiet p, line m t ≠ .hi) : decode m p = decode off p := by
  induction p with
  | done => rfl
  | readAt t no yes ih _ =>
    have u : line m t=.lo := by
      cases v : line m t with
      | lo => rfl
      | hi => exact (a t List.mem_cons_self v).elim
    rw [decode,decode,u,line_off]
    exact ih fun i h => a _ (List.mem_cons_of_mem _ h)

theorem adaptive {p : Plan} (a : ∀ m, decode m p=m) :
    6≤(quiet p).length ∧ 9≤bill (quiet p) := by
  apply lower
  intro r j
  apply Classical.byContradiction
  intro t
  have h := silent (m:=live r j) p (fun q u w => t ⟨q,u,w⟩)
  rw [a,a] at h
  cases h

theorem threshold :
    six.length=6 ∧ bill six=9 ∧
    (∀ m n, (∀ t ∈ six, line m t=line n t) → m=n) ∧
    ∀ p : Plan, (∀ m, decode m p=m) → 6≤(quiet p).length ∧ 9≤bill (quiet p) :=
  ⟨rfl,rfl,fun _ _ h => identified h,fun _ a => adaptive a⟩

end Xinghan.Marked.Listen
