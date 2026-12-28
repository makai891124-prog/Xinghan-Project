import FifteenFrameMeeting

/-!
只用每次二择一的分支和非互相混淆的要求，得到一般的容量界。对含比较问题的一组影子使用此界。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

variable {A B : Type}
inductive Learn (view : A → B → Bool) : (A → Prop) → Nat → Prop where
  | done {p t} (unique : ∀ x y, p x → p y → x=y) : Learn view p t
  | branch {p t} (k : B) (step : ∀ b, Learn view (fun x => p x ∧ view x k=b) t) :
      Learn view p (t+1)

theorem mass {view : A → B → Bool} {p : A → Prop} {t} (h : Learn view p t)
    (f : Word n → A) (inj : Function.Injective f) (u : Spent n)
    (one : ∀ x, u x≤1) (live : ∀ x, 0<u x → p (f x)) : amount n u≤2^t := by
  induction h generalizing u with
  | @done p t unique =>
    have a := one_sum one (fun x y hx hy => inj (unique _ _ (live _ hx) (live _ hy)))
    have b := pow_enough t
    omega
  | @branch p t k _ ih =>
    let g (b : Bool) (x : Word n) := if view (f x) k=b then u x else 0
    have l : u=(fun x => g false x + g true x) := by
      funext x; unfold g;cases view (f x) k <;> simp
    have r (b : Bool) : amount n (g b)≤2^t := by
      apply ih
      · intro x;unfold g;split
        · exact one x
        omega
      intro x d
      unfold g at d
      split at d
      next e => exact ⟨live x d,e⟩
      omega
    rw [l,sum_add,Nat.pow_succ]
    have i := r false
    have j := r true
    omega

theorem trees {view : A → B → Bool} {t} (h : Learn view (fun _ => True) t)
    (f : Word n → A) (inj : Function.Injective f) : n≤t := by
  have v := mass h f inj (fun _ => 1) (fun _ => Nat.le_refl _) (fun _ _ => True.intro)
  rw [uniform,Nat.mul_one] at v
  apply Nat.le_of_not_gt
  intro u
  exact Nat.not_lt.mpr v (Nat.pow_lt_pow_right (by decide) u)

theorem checklist (view : A → B → Bool) (r : List B) (p : A → Prop)
    (u : ∀ x y, p x → p y → (∀ q ∈ r, view x q=view y q) → x=y) :
    Learn view p r.length := by
  induction r generalizing p with
  | nil => exact .done (fun x y a b => u x y a b (by simp))
  | cons q r ih =>
    apply Learn.branch q
    intro b
    apply ih
    rintro x y ⟨a,g⟩ ⟨f,h⟩ l
    apply u x y a f
    intro k m
    rcases List.mem_cons.mp m with rfl|t
    · exact g.trans h.symm
    exact l k t

theorem remote_floor {s : List (Shadow n)} (h : Paid 1 s) : n≤(links s).length := by
  apply trees (view:=@ask n) _ (fun x : Word n => x) (fun _ _ e => e)
  apply checklist
  intro x y _ _ e
  apply (diff_zero x y).mp
  apply Classical.byContradiction
  intro f
  have d (r : List Link) (a : ∀ q ∈ r, ask x q=ask y q) : hits (diff x y) r=0 := by
    induction r with
    | nil => rfl
    | cons q r ih =>
      rw [hits,two_links,a _ (by simp),ih (fun k v => a k (by simp [v]))]
      simp
  have b := h.probe _ f
  rw [d _ e] at b
  omega

end Xinghan.Marked.Contact.Span.Echo.Compass
