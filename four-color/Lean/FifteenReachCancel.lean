import FifteenReachFlip

/-!
泛化到任一能交换、两项相同即可抵消的求和。对合法记录逐对拿掉。这个结论既适用于一位读数，也适用于整份有理式。
-/
namespace Xinghan.Marked.Contact.Span.Reach
open Q
variable {n : Nat}

variable {X V : Type}

structure Parity (V : Type) where
  blank : V
  sum : V → V → V
  erase : ∀ x y, sum x (sum x y)=y
  swap : ∀ x y z, sum x (sum y z)=sum y (sum x z)

def total (p : Parity V) (f : X → V) : List X → V
  | [] => p.blank
  | x::s => p.sum (f x) (total p f s)

theorem permute (p : Parity V) (f : X → V) {s t} (h : List.Perm s t) :
    total p f s=total p f t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total,ih]
  | swap _ _ _ => exact p.swap _ _ _
  | trans _ _ a b => exact a.trans b

theorem vanish [DecidableEq X] (p : Parity V) (f : X → V)
    (g : X → X) (l : List X) (h : l.Nodup)
    (k : ∀ x∈l, g x ∈ l ∧ g x≠x ∧ g (g x)=x ∧ f (g x)=f x) :
    total p f l=p.blank := by
  induction len : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => rfl
    | cons x l =>
      obtain ⟨h₀,h₁⟩ := List.nodup_cons.mp h
      obtain ⟨a,b,c,d⟩ := k x (by simp)
      have u : g x ∈ l := (List.mem_cons.mp a).resolve_left b
      have r : (l.erase (g x)).length<n := by
        rw [List.length_erase_of_mem u]
        rw [List.length_cons] at len
        omega
      rw [total,permute p f (List.perm_cons_erase u),total,d,p.erase]
      apply ih _ r _ (h₁.erase _) _ rfl
      intro y m
      obtain ⟨i,j⟩ := h₁.mem_erase_iff.mp m
      obtain ⟨v,s,t,z⟩ := k y (List.mem_cons_of_mem _ j)
      have diff : g y≠x := by
        intro e;rw [e] at t; exact i t.symm
      refine ⟨h₁.mem_erase_iff.mpr ⟨?_,(List.mem_cons.mp v).resolve_left diff⟩,s,t,z⟩
      intro e
      rw [e,c] at t
      exact h₀ (t.symm ▸ j)

def compatible (l : List Q) := 0∉l

theorem left_cancel (p : Parity V) (f : Q × Q → V) (k : EndFilm)
    (l : List (Q × Q)) (h : l.Nodup)
    (all : ∀ w, w∈l ↔ compatible (lf k w.1 w.2))
    (same : ∀ x y, f (stepL k x y)=f (x,y)) :
    total p f l=p.blank := by
  apply vanish p f (fun w => stepL k w.1 w.2) l h
  rintro ⟨x,y⟩ u
  have a := (all _).mp u
  refine ⟨(all _).mpr ?_,movesL _ _ _ a,stepL_twice k x y,same _ _⟩
  exact fun e => a ((permL k x y).mem_iff.mp e)

theorem right_cancel (p : Parity V) (f : Q × Q → V) (u v : Q)
    (l : List (Q × Q)) (h : l.Nodup)
    (all : ∀ w, w∈l ↔ compatible (rf u v w.1 w.2))
    (same : ∀ z r, f (stepR u v z r)=f (z,r)) :
    total p f l=p.blank := by
  apply vanish p f (fun w => stepR u v w.1 w.2) l h
  rintro ⟨z,r⟩ m
  have a := (all _).mp m
  refine ⟨(all _).mpr ?_,movesR _ _ _ _,stepR_twice u v z r,same _ _⟩
  exact fun e => a ((permR u v z r).mem_iff.mp e)


def respects (v : List Q → List Q → V) :=
  ∀ {m n : List Q}, m.Perm n → ∀ l, v m l=v n l

/-- Near positions can be repeated arbitrarily. The contribution can
    depend on all other fixed data, folded into the function v. -/
theorem invisibleL (p : Parity V) (v : List Q → List Q → V) (good : respects v)
    (k : EndFilm) (l : List (Q × Q)) (h : l.Nodup)
    (all : ∀ w, w∈l ↔ compatible (lf k w.1 w.2)) (m : List NearEdge) :
    total p (fun w => v (lf k w.1 w.2)
      (m.map fun e => atLeft k w.1 w.2 ⟨e.val,by omega⟩)) l=p.blank := by
  apply left_cancel p _ k _ h all
  intro x y
  obtain ⟨s,t⟩ := screenL k x y m
  simp only [t,good s]

theorem invisibleR (p : Parity V) (v : List Q → List Q → V) (good : respects v)
    (u a : Q) (l : List (Q × Q)) (h : l.Nodup)
    (all : ∀ w, w∈l ↔ compatible (rf u a w.1 w.2)) (m : List NearEdge) :
    total p (fun w => v (rf u a w.1 w.2)
      (m.map fun e => atRight u a w.1 w.2 ⟨e.val,by omega⟩)) l=p.blank := by
  apply right_cancel p _ u a _ h all
  intro z r
  obtain ⟨s,t⟩ := screenR u a z r m
  simp only [t,good s]

end Xinghan.Marked.Contact.Span.Reach
