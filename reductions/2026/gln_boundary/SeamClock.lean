import SeamScan
import SeamFaceTop

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
open Classical
open Matrix
variable {T : Type} {m k : ℕ}

def census : List (Short K n) → Short K n
  | [] => 0
  | f :: fs => f^3 + (1 + f^3) * census fs

lemma census_eq (l : List (Retained n → K)) :
    census (l.map p.fromRecord) = p.combineRecords l := by
  induction l with
  | nil => rfl
  | cons f l ih => rw [List.map_cons,census,combineRecords,ih]

/-- A single time index is used for both inputs. Only retained readings are
required to evaluate this matrix. The permitted pairs may be correlated. -/
def synchronized (order : List T) (a b : T → Retained n → K) : Short K n :=
  census (order.map fun t => p.fromRecord (a t) * p.fromRecord (b t))

def seenBy (order : List T) (l r : T → Table K n) (x : Word n) : Prop :=
  ∃ t ∈ order, l t x ≠ 0 ∧ r t x ≠ 0

lemma joint_exact {l r : T → Table K n} (hl : ∀ t, p.Exact (l t)) (order : List T) :
    p.Exact (indicator K (seenBy order l r)) := by
  intro x hx
  simp [indicator,seenBy,fun t => hl t x hx]

theorem synchronized_eq (order : List T) (l r : T → Table K n)
    (hl : ∀ t, p.Exact (l t)) (hr : ∀ t, p.Exact (r t)) :
    p.synchronized order (fun t => p.recorded (l t)) (fun t => p.recorded (r t)) =
      p.action (indicator K (seenBy order l r)) := by
  let f := fun t => l t * r t
  have hf (t : T) : p.Exact (f t) := fun x hx => by simp [f,hl t x hx]
  have star (t : T) : p.fromRecord (p.recorded (l t)) * p.fromRecord (p.recorded (r t)) =
      p.fromRecord (p.recorded (f t)) := by
    rw [p.record_op (hl t),p.record_op (hr t),p.record_op (hf t),← p.action_mul]
  have hlist : ∀ a ∈ order.map f, p.Exact a := by
    intro a ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    exact hf t
  have he : responseFlags (order.map f) = indicator K (seenBy order l r) := by
    funext x
    have hx : visible (order.map f) x ↔ seenBy order l r x := by
      simp [visible,f,seenBy,not_or]
    simp only [responseFlags,indicator,hx]
  rw [← he,← p.build_flags _ hlist,← p.census_eq]
  simp only [synchronized,star,List.map_map,Function.comp_def]

theorem synchronized_rank (order : List T) (l r : T → Table K n)
    (hl : ∀ t, p.Exact (l t)) (hr : ∀ t, p.Exact (r t)) :
    (p.synchronized order (fun t => p.recorded (l t)) (fun t => p.recorded (r t))).rank =
      Fintype.card {x // seenBy order l r x} := by
  rw [p.synchronized_eq order l r hl hr,p.action_rank (p.joint_exact hl order),
    Fintype.card_subtype,Fintype.card_subtype]
  simp [indicator]

theorem clock_exit (hn : 3 ≤ n) (order : List T) (l r : T → Table K n)
    (hl : ∀ t, p.Exact (l t)) (hr : ∀ t, p.Exact (r t)) :
    0 < (p.synchronized order (fun t => p.recorded (l t)) (fun t => p.recorded (r t))).rank ↔
    ∃ t ∈ order, ∃ d, keep d ∧ cost d ≤ 2*n-3 ∧ p.moment (l t * r t) d ≠ 0 := by
  rw [p.synchronized_rank order l r hl hr,Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨x,t,ht,hx⟩⟩
    exact ⟨t,ht,(p.glue hn _ _ (hl t)).mp ⟨x,hx⟩⟩
  · rintro ⟨t,ht,h⟩
    obtain ⟨x,hx⟩ := (p.glue hn _ (r t) (hl t)).mpr h
    exact ⟨⟨x,t,ht,hx⟩⟩

theorem clock_face (hn : 3 ≤ n) (order : List T) (l r : T → Table K n)
    (hl : ∀ t, p.OnFace (l t)) (hr : ∀ t, p.Exact (r t)) :
    0 < (p.synchronized order (fun t => p.recorded (l t)) (fun t => p.recorded (r t))).rank ↔
    ∃ t ∈ order, ∃ d, keep d ∧ cost d ≤ n ∧ p.moment (l t * r t) d ≠ 0 := by
  rw [p.synchronized_rank order l r (fun t => p.exact_face (hl t)) hr,Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨x,t,ht,hx⟩⟩
    exact ⟨t,ht,(p.face_glue hn _ _ (hl t)).mp ⟨x,hx⟩⟩
  · rintro ⟨t,ht,h⟩
    obtain ⟨x,hx⟩ := (p.face_glue hn _ (r t) (hl t)).mpr h
    exact ⟨⟨x,t,ht,hx⟩⟩

/-- In particular neither the graph nor the endpoint identification changes. -/
theorem clock_on_graph (hn : 3 ≤ n) (s : Side n m) (u : Side n k)
    (order : List T) (a : T → Word m) (b : T → Word k) :
    0 < (p.synchronized order (fun t => p.recorded (p.response s (a t)))
      (fun t => p.recorded (p.response u (b t)))).rank ↔
    ∃ t ∈ order, ∃ d, keep d ∧ cost d ≤ 2*n-3 ∧ p.reading s u (a t) (b t) d ≠ 0 :=
  p.clock_exit hn order _ _ (fun t => p.response_exact s (a t)) (fun t => p.response_exact u (b t))

end Palette
end Xinghan.Boundary
