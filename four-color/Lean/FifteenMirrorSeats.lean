import FifteenMirrorMove

/-!
每条非空环的第一条入边作为代表。登记一条代表边和相应的整段作用，所有虚线都按相同名字取值。
-/
namespace Xinghan.Marked.Mirror

open Q
variable {E : Type} {B : List (List (E × E))} {A : List (E × E)}
variable {f g h : E → P} {i j k : P} {e m t : E} {M : List E}
variable {D : List (E × Mark)}

def tickets (f : E → P) : List (List (E × E)) → List (E × Mark)
  | [] => []
  | []::B => tickets f B
  | ((e,m)::A)::B => (e,record (letters f ((e,m)::A))) :: tickets f B

def chairs (B : List (List (E × E))) := (tickets (bare : E → P) B).map Prod.fst

def accept (D : List (E × Mark)) (g : E → P) :=
  ∀ p ∈ D, act p.2 (g p.1)=some (g p.1)

theorem chairs_eq (B : List (List (E × E))) (f : E → P) :
    (tickets f B).map Prod.fst=chairs B := by
  unfold chairs
  induction B with
  | nil => rfl
  | cons A B ih =>
    cases A with
    | nil => exact ih
    | cons _ _ => exact congrArg (List.cons _) ih

theorem chairs_in (B : List (List (E × E))) : chairs B⊆ribs B := by
  induction B with
  | nil => exact List.Subset.refl _
  | cons A B ih =>
    cases A with
    | nil => exact ih
    | cons p A =>
      obtain ⟨e,m⟩ := p
      intro x hx
      change x∈e::chairs B at hx
      rcases List.mem_cons.mp hx with h|h
      · exact h ▸ List.mem_cons_self
      exact List.mem_append_right _ (ih h)

open List in
theorem seats (B : List (List (E × E))) : chairs B <+ ribs B := by
  induction B with
  | nil => exact .slnil
  | cons A B ih =>
    cases A with
    | nil => exact ih
    | cons p A =>
      obtain ⟨e,m⟩ := p
      exact List.Sublist.cons_cons _ (ih.trans (List.sublist_append_right (rim A) (ribs B)))

theorem occupied {d : Mark} : accept ((e,d)::D) g ↔ act d (g e)=some (g e) ∧ accept D g := by
  simp [accept]

theorem checked :
    accept (tickets f (((e,m)::A)::B)) g ↔
      run (letters f ((e,m)::A)) (g e)=some (g e) ∧ accept (tickets f B) g := by
  rw [tickets,occupied,record_eq]

theorem check_necessary (p : Proper (web B) g) (a : Agree g f (wires B)) :
    accept (tickets f B) g := by
  induction B with
  | nil => simp [accept,tickets]
  | cons A B ih =>
    have t : accept (tickets f B) g :=
      ih (fun v hv => p v (List.mem_append_right _ hv)) (fun x hx => a x (List.mem_append_right _ hx))
    cases A with
    | nil => exact t
    | cons v A =>
      obtain ⟨e,m⟩ := v
      have l : Proper (loop ((e,m)::A)) g := fun v hv => p v (List.mem_append_left _ hv)
      have u : Agree g f (pins ((e,m)::A)) := fun x hx => a x (List.mem_append_left _ hx)
      rw [checked,←same_rim u]
      exact ⟨path_front ((line_at _ g e).mp l),t⟩

end Xinghan.Marked.Mirror
