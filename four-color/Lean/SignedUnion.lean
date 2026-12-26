import SignCube
import ClauseSurgery

/-! 对出口指示函数做带符号的容斥。每个叶子只取逐位二项和的乘积。
零频给出出口数，高频能指认一次局部翻转。 -/

namespace Xinghan.SignCube

open Xinghan.Clauses (Fires Event Avoids)
open Xinghan.Fixed (raiseBit switchCube)
open Classical
variable {I : Type}

def cap (P Q : Event I) : Event I := fun i b => P i b ∧ Q i b

theorem fires_cap (P Q : Event I) (x : I → Bool) :
    Fires (cap P Q) x ↔ Fires P x ∧ Fires Q x :=
  ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩

noncomputable def single (P : Event I) (i : I) (b : Bool) : Int := if P i b then 1 else 0

theorem single_prod (L : List I) (P : Event I) (x : I → Bool) :
    (L.map (fun i => single P i (x i))).prod = if ∀ i ∈ L, P i (x i) then (1 : Int) else 0 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.prod_cons,ih]
    by_cases h : P i (x i) <;> simp [single,h]

noncomputable def atom (L : List I) (t : I → Bool) (P : Event I) : Int :=
  (L.map (fun i => single P i false * sigma (t i) false +
    single P i true * sigma (t i) true)).prod

theorem atom_eq {L : List I} (nd : L.Nodup) (all : ∀ i, i ∈ L) (t : I → Bool) (P : Event I) :
    atom L t P = walsh L (indicator (Fires P)) t := by
  rw [atom,← walsh_product L nd]
  have H : (fun x : I → Bool => (L.map fun i => single P i (x i)).prod) =
      indicator (Fires P) := by
    funext x
    rw [single_prod]
    have eq : (∀ i ∈ L, P i (x i)) ↔ Fires P x :=
      ⟨fun f i => f i (all i),fun f i _ => f i⟩
    simp only [eq,indicator]
  rw [H]

noncomputable def signed (L : List I) (t : I → Bool) : Event I → List (Event I) → Int
  | P, [] => atom L t P
  | P, A :: T => signed L t P T - signed L t (cap P A) T

theorem signed_eq {L : List I} (nd : L.Nodup) (all : ∀ i, i ∈ L)
    (t : I → Bool) (P : Event I) (T : List (Event I)) :
    signed L t P T = walsh L (indicator (fun x => Fires P x ∧ Avoids T x)) t := by
  induction T generalizing P with
  | nil =>
    have eq : (fun x => Fires P x ∧ Avoids [] x) = Fires P := by
      funext x
      simp [Avoids]
    rw [signed,eq,atom_eq nd all]
  | cons A T ih =>
    rw [signed,ih,ih,Int.sub_eq_iff_eq_add,← walsh_add]
    have eq : indicator (fun x => Fires P x ∧ Avoids T x) =
        (fun x => indicator (fun y => Fires P y ∧ Avoids (A :: T) y) x +
          indicator (fun y => Fires (cap P A) y ∧ Avoids T y) x) := by
      funext x
      by_cases a : Fires A x <;> simp [indicator,Clauses.avoids_iff,Sieve.hit_cons,fires_cap,a]
    rw [eq]

noncomputable def response (L : List I) (t : I → Bool) (T : List (Event I)) :=
  signed L t (fun _ _ => True) T

theorem response_eq {L : List I} (nd : L.Nodup) (all : ∀ i, i ∈ L)
    (t : I → Bool) (T : List (Event I)) :
    response L t T = walsh L (indicator (Avoids T)) t := by
  rw [response,signed_eq nd all]
  simp [Fires]

theorem response_count {L : List I} (nd : L.Nodup) (all : ∀ i, i ∈ L) (T : List (Event I)) :
    response L (fun _ => false) T = (Sieve.count (switchCube L) (Avoids T) : Int) := by
  rw [response_eq nd all,walsh_count]

theorem response_exit {L : List I} (nd : L.Nodup) (all : ∀ i, i ∈ L)
    {t : I → Bool} {T : List (Event I)} (h : response L t T ≠ 0) : Clauses.Exit T := by
  rw [response_eq nd all] at h
  obtain ⟨x,_,ok⟩ := observed h
  exact ⟨x,ok⟩

/-- 把待动的那一位排在表首。非零的带符号和迫使某条平行边两端读数不同。 -/
theorem pivotal {i : I} {L : List I} {P : (I → Bool) → Prop} {t : I → Bool}
    (fresh : i ∉ L) (used : t i = true) (h : walsh (i :: L) (indicator P) t ≠ 0) :
    ∃ x, x i = false ∧ (P x ↔ ¬ P (raiseBit i x)) := by
  rw [walsh_cons i L fresh,used] at h
  obtain ⟨x,m,ne⟩ := exists_nonzero h
  refine ⟨x,Fixed.cube_off m fresh,?_⟩
  by_cases a : P x <;> by_cases b : P (raiseBit i x) <;>
    simp [a,b,indicator,sigma] at ne ⊢


theorem character_sign (L : List I) (t x : I → Bool) :
    character L t x = 1 ∨ character L t x = -1 := by
  induction L with
  | nil => exact .inl rfl
  | cons i L ih =>
    have m : character (i :: L) t x = sigma (t i) (x i) * character L t x := rfl
    rw [m]
    rcases ih with h|h <;> rw [h] <;> unfold sigma <;> split <;> decide

/-- 真正只剩一个出口时，所有频率都保留了它的符号。 -/
theorem unique_response {L : List I} (nd : L.Nodup) (all : ∀ i, i ∈ L)
    (t : I → Bool) {T : List (Event I)} {x : I → Bool} (hx : Avoids T x)
    (unique : ∀ y, Avoids T y → y = x) :
    response L t T = character L t x := by
  rw [response_eq nd all,walsh,total]
  rw [sum_single (Fixed.cube_nodup nd) (Fixed.cube_total all x)]
  · simp [indicator,hx]
  · intro y _ ne
    simp [indicator,mt (unique y) ne]

theorem recover_unique {L : List I} (nd : L.Nodup) (all : ∀ i, i ∈ L)
    (i : I) {T : List (Event I)} {x : I → Bool} (hx : Avoids T x)
    (unique : ∀ y, Avoids T y → y = x) :
    response L (fun j => decide (j = i)) T = if x i then -1 else 1 := by
  rw [unique_response nd all _ hx unique]
  have prod (R : List I) (off : i ∉ R) :
      character R (fun j => decide (j = i)) x = 1 := by
    induction R with
    | nil => rfl
    | cons j R ih =>
      have m := mt List.mem_cons.mpr off
      unfold character at *
      rw [List.map_cons,List.prod_cons,ih (fun h => m (.inr h))]
      simp [sigma,Ne.symm (show i ≠ j from fun h => m (.inl h))]
  obtain ⟨a,b,e⟩ := List.append_of_mem (all i)
  rw [e] at nd ⊢
  have n := List.nodup_append.mp nd
  have no : i ∉ a := by
    intro h
    exact n.2.2 i h i (by simp) rfl
  have one := prod a no
  have two := prod b (List.nodup_cons.mp n.2.1).1
  unfold character at *
  rw [List.map_append,List.prod_append,List.map_cons,List.prod_cons,one,two]
  simp [sigma]


end Xinghan.SignCube
