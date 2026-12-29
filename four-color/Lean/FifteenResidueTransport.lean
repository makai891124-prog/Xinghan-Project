import FifteenResidueDefect

/-!
可逆换标。把同一张有限读数表用两个不同坐标系求和，逐项证明两种次序给出同值。
-/
namespace Xinghan.Marked.Residue
open Lean.Grind
variable {n : Nat} {K : Type} [Field K] [IsCharP K 2]

variable {x y : K}

theorem grid_zero (x y : K) : grid x y n (fun _ => 0)=0 := by
  have h := grid_scale x y 0 (fun _ : Fin n → K => (0:K))
  simpa only [Semiring.zero_mul] using h

theorem interchange {m : Nat} (x y : K) (f : (Fin n → K) → (Fin m → K) → K) :
    grid x y n (fun u => grid x y m (f u)) =
    grid x y m (fun v => grid x y n (fun u => f u v)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [grid,orbit,grid_sum,ih]

omit [Field K] [IsCharP K 2] in
theorem front_eq {z : K} {u : Fin (n+1) → K} {v : Fin n → K} :
    front z v=u ↔ z=u 0 ∧ v=(fun i => u i.succ) := by
  constructor
  · rintro rfl; simp [front]
  rintro ⟨rfl,rfl⟩
  funext i
  exact Fin.cases (by simp [front]) (fun j => by simp [front]) i

open Classical in
theorem singleton_sum (e : delta x y≠0) (v : Fin n → K) (h : onGrid x y v) (a : K) :
    grid x y n (fun u => if u=v then a else 0)=a := by
  induction n with
  | zero =>
    have r : (fun i : Fin 0 => (Fin.elim0 i:K))=v := funext fun i => Fin.elim0 i
    simp only [grid,r,ite_true]
  | succ n ih =>
    have eq (z : K) :
        grid x y n (fun u => if front z u=v then a else 0) =
          if z=v 0 then a else 0 := by
      by_cases p : z=v 0
      · simp only [front_eq,p,true_and,ite_true]
        exact ih (fun i => v i.succ) (fun i => h i.succ)
      simp only [front_eq,p,false_and,ite_false,grid_zero]
    simp only [grid,orbit,eq]
    have g := h 0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    obtain ⟨_,_,_⟩ := distinct_roots e
    obtain ⟨_,_,_⟩ := nonzero _ _ e
    grind


def change (x y : K) (f g : (Fin n → K) → Fin n → K) :=
  (∀ u, onGrid x y u → onGrid x y (f u) ∧ g (f u)=u) ∧
  (∀ v, onGrid x y v → onGrid x y (g v) ∧ f (g v)=v)

variable {f g : (Fin n → K) → Fin n → K}

open Classical in
theorem transport (e : delta x y≠0) (h : change x y f g) (a : (Fin n → K) → K) :
    grid x y n (fun u => a (f u))=grid x y n a := by
  let table := fun u v : Fin n → K => if v=f u then a v else 0
  have left (u) (p : onGrid x y u) : a (f u) = grid x y n (table u) := by
    rw [← singleton_sum e _ (h.1 u p).1 (a (f u))]
    apply grid_congr;intro v _
    unfold table;split <;> simp_all only
  rw [grid_congr _ _ _ _ left,interchange]
  refine grid_congr _ _ _ _ ?_
  intro v q
  rw [← singleton_sum e _ (h.2 v q).1 (a v)]
  apply grid_congr; intro u p
  have eq : v=f u ↔ u=g v := by
    constructor
    · rintro rfl;exact (h.1 u p).2.symm
    rintro rfl;exact (h.2 v q).2.symm
  simp only [table,eq]

theorem top_transport (e : delta x y≠0) (h : change x y f g) (a b : Terms K n)
    (s : ∀ u, onGrid x y u → eval u a=eval (f u) b) :
    top (quad x y) (delta x y) a=top (quad x y) (delta x y) b := by
  have z := grid_congr x y (fun u => eval u a) (fun u => eval (f u) b) s
  rw [transport e h (fun u => eval u b),whole,whole] at z
  have nz : delta x y^n ≠ 0 := fun bad => e (Field.of_pow_eq_zero _ _ bad)
  grind

end Xinghan.Marked.Residue
