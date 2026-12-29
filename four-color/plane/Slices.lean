import Mixed

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {I A B : Type}


/-- Sum over labelled positions in a list. Even two equal entries occur
    separately. The arguments are the current element, prefix and suffix. -/
def cuts (term : A → List A → List A → Digit) (p : List A) : List A → Digit
  | [] => 0
  | a :: r => term a p r + cuts term (p ++ [a]) r

theorem cuts_map (term : B → List B → List B → Digit) (g : A → B)
    (p r : List A) :
    cuts term (p.map g) (r.map g) =
      cuts (fun a q t => term (g a) (q.map g) (t.map g)) p r := by
  induction r generalizing p with
  | nil => rfl
  | cons a r ih =>
    rw [List.map_cons,cuts,cuts,← ih]
    simp

theorem cuts_eq (v w : A → List A → List A → Digit) (p r : List A)
    (h : ∀ a q t, p ++ r = q ++ a :: t → v a q t = w a q t) :
    cuts v p r = cuts w p r := by
  induction r generalizing p with
  | nil => rfl
  | cons a r ih =>
    rw [cuts,cuts,h a p r rfl]
    apply congrArg (_ + ·)
    apply ih
    intro b q t he
    apply h
    simpa using he

lemma mixed_cuts (term : A → List A → List A → (I → Digit) → Digit)
    (p r : List A) (l : List I) (s : I → Digit) :
    mixed l (fun v => cuts (fun a q t => term a q t v) p r) s =
      cuts (fun a q t => mixed l (term a q t) s) p r := by
  induction r generalizing p with
  | nil => exact mixed_zero l s
  | cons a r ih =>
    simp only [cuts,mixed_sum,ih]

lemma telescoping (f g : A → Digit) (p r : List A) :
    (p.map g).prod * ((r.map f).prod - (r.map g).prod) =
    cuts (fun a q t => (f a - g a) * ((q.map g).prod * (t.map f).prod)) p r := by
  induction r generalizing p with
  | nil => simp [cuts]
  | cons a r ih =>
    rw [cuts,← ih]
    simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons,
      List.map_nil,List.prod_nil,mul_one]
    ring

/-- Column expansion of the ordinary permanent. Repeated rows are labelled.
    Only its square case is used. -/
def perm : List I → List (I → Digit) → Digit
  | [], _ => 1
  | i :: l, a => cuts (fun c q t => c i * perm l (q ++ t)) [] a

structure Term (I : Type) where
  coeff : I → Digit
  body : (I → Digit) → Digit

def Term.atSlot (u : Term I) (i : I) (a : Digit) : Term I :=
  ⟨u.coeff,fun t => u.body (update t i a)⟩

def AffineOn (u : Term I) (l : List I) : Prop :=
  ∀ i ∈ l, ∀ s, vary i u.body s = u.coeff i

def product (a : List (Term I)) (s : I → Digit) : Digit :=
  (a.map (fun u => u.body s)).prod

lemma product_step (i : I) (r : List (Term I)) (s : I → Digit) :
    vary i (product r) s =
    cuts (fun a q t => vary i a.body s *
      product (q.map (fun u => u.atSlot i 1) ++ t.map (fun u => u.atSlot i 2)) s) [] r := by
  have h := telescoping (fun u : Term I => u.body (update s i 2))
    (fun u => u.body (update s i 1)) [] r
  simpa only [product,vary,List.map_append,List.prod_append,List.map_map,
    List.map_nil,List.prod_nil,one_mul,comp_def,Term.atSlot] using h

theorem restrict_term (u : Term I) (a : Digit) {i : I} {l : List I}
    (ha : AffineOn u (i :: l)) (h : i ∉ l) : AffineOn (u.atSlot i a) l := by
  intro j hj s
  have e : j ≠ i := fun e => h (e ▸ hj)
  change u.body (update (update s j 2) i a) - u.body (update (update s j 1) i a) = u.coeff j
  rw [update_comm e,update_comm e]
  exact ha _ (List.mem_cons_of_mem _ hj) (update s i a)

end Xinghan.Plane
