import Deadline
import Routing
import Obstruction
import Renorm
import Boundary

/-! A common exact theorem linking geometry, all continuations, and
the two-arm table. All profiles are admitted as possible added sites. -/
namespace Third
open Replay Replay.Hist Geodesic
variable {Q : Type}

def table (qs : List Q) : System (Profile Q) :=
  qs.map fun i => (fun a => a i, 1)

def invisible (qs : List Q) (a p b : Profile Q) :=
  let h := join (point a) (point b)
  ∀ k, price (table qs) (join h k) = price (table qs) (join (join h (point p)) k)

theorem insertion (qs : List Q) (a p b : Profile Q) :
    invisible qs a p b ↔ ∀ i ∈ qs, a i = b i → p i = a i := by
  unfold invisible
  refine (Replay.between (table qs) a b p).trans ?_
  induction qs with
  | nil => simp [d,table,price]
  | cons i qs ih =>
    have tri := bound (table qs) (point a) (point p) (point b)
    rw [singleton,comm (table qs) (point p) (point b)] at tri
    change d (table qs) a b + 0 ≤ d (table qs) a p + d (table qs) b p at tri
    rw [List.forall_mem_cons,←ih]
    change d (((fun x => x i),1)::table qs) a p +
      d (((fun x => x i),1)::table qs) b p =
      d (((fun x => x i),1)::table qs) a b ↔ _
    rw [Boundary.d_step,Boundary.d_step,Boundary.d_step]
    cases ha : a i <;> cases hb : b i <;> cases hp : p i <;> simp <;> omega

theorem silent_iff (qs : List Q) (full : ∀ i, i ∈ qs) (a p b : Profile Q) :
    invisible qs a p b ↔ Geodesic.between a p b := by
  rw [insertion]
  exact ⟨fun h i => h i (full i),fun h i _ => h i⟩

theorem bridge (qs : List Q) (full : ∀ i, i ∈ qs) (a b c d : Profile Q)
    (ph : Q → Fin 4 → Bool) :
    (∀ i, ¬ Routing.minusEvent (Routing.four (a i) (b i) (c i) (d i) (ph i))) ↔
    ∃ p, invisible qs a p c ∧ invisible qs b p d := by
  simp only [silent_iff qs full, Routing.no_click_iff]

end Third

