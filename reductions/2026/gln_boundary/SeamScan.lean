import SeamCorrection

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
open Classical
open Matrix
variable {m k : ℕ}

def recorded (f : Table K n) : Retained n → K :=
  fun d => p.moment f d.1

def recoverTable (a : Retained n → K) : Table K n :=
  p.fill ((p.readingsEquiv n).symm a)

lemma recorded_recover (a : Retained n → K) :
    p.recorded (p.recoverTable a) = a := (p.readingsEquiv n).apply_symm_apply a

lemma recover_exact {f : Table K n} (h : p.Exact f) :
    p.recoverTable (p.recorded f) = f := by
  exact p.same (p.fill_exact _) h fun d hd => congrFun (p.recorded_recover _) ⟨d,hd⟩

def fromRecord (a : Retained n → K) :=
  p.smallHankel (p.recoverTable a) * p.correction n

lemma record_op {f : Table K n} (h : p.Exact f) :
    p.fromRecord (p.recorded f) = p.action f := by
  rw [fromRecord,p.recover_exact h,p.correct h]

include p in
lemma field_cube (x : K) : x^3 = if x ≠ 0 then 1 else 0 := by
  by_cases h : x = 0
  · simp [h]
  obtain ⟨a,rfl⟩ := p.onto x h
  rw [p.cube,ite_eq_left (p.nz _)]

def visible (f : List (Table K n)) (x : Word n) : Prop :=
  ∃ g ∈ f, g x ≠ 0

def responseFlags (f : List (Table K n)) : Table K n :=
  indicator K (visible f)

include p in
lemma union_head (f : Table K n) (l : List (Table K n)) :
    responseFlags (f :: l) = f^3 + (1 + f^3) * responseFlags l := by
  funext x
  have he : visible (f::l) x ↔ f x ≠ 0 ∨ visible l x := by simp [visible]
  by_cases h : f x = 0 <;> simp [responseFlags,indicator,he,Pi.pow_apply,p.field_cube,h,p.twice]

def combineRecords : List (Retained n → K) → Short K n
  | [] => 0
  | a :: l => (p.fromRecord a)^3 + (1 + (p.fromRecord a)^3) * combineRecords l

lemma build_flags (l : List (Table K n)) (h : ∀ f ∈ l, p.Exact f) :
    p.combineRecords (l.map p.recorded) = p.action (responseFlags l) := by
  induction l with
  | nil =>
    have hz : responseFlags ([] : List (Table K n)) = 0 := by
      funext x
      simp [responseFlags,indicator,visible]
    have he : diagonal (p.ordered (0 : Table K n)) = 0 := by
      ext i j
      simp [diagonal_apply,ordered]
    rw [List.map_nil,combineRecords,hz,action,he,mul_zero,zero_mul]
  | cons f l ih =>
    have ht : ∀ g ∈ l, p.Exact g := fun g hg => h _ (List.mem_cons_of_mem _ hg)
    rw [List.map_cons,combineRecords,p.record_op (h f (List.mem_cons_self ..)),ih ht,
      p.union_head,p.action_add,p.action_mul,p.action_add,p.action_one,p.action_cube]

def scan (s : Side n m) (l : List (Word m)) :=
  p.combineRecords (l.map (fun a => p.recorded (p.response s a)))

theorem scan_eq (s : Side n m) (l : List (Word m)) (h : ∀ a, a ∈ l) :
    p.scan s l = p.action (indicator K s.extendsWord) := by
  have hex : ∀ f ∈ l.map (p.response s), p.Exact f := by
    intro f hf
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
    exact p.response_exact _ _
  have eq : responseFlags (l.map (p.response s)) = indicator K s.extendsWord := by
    funext x
    have hh : visible (l.map (p.response s)) x ↔ s.extendsWord x := by
      rw [Side.extendsWord,p.response_proper]
      simp [visible,h]
    simp only [responseFlags,indicator,hh]
  rw [← eq,← p.build_flags _ hex,List.map_map]
  rfl

theorem scan_pair (s : Side n m) (t : Side n k)
    (l : List (Word m)) (r : List (Word k)) (hl : ∀ a, a ∈ l) (hr : ∀ b, b ∈ r) :
    (p.scan s l * p.scan t r).rank = Fintype.card (s.intersect t) := by
  have hf : p.Exact (indicator K s.extendsWord * indicator K t.extendsWord) := by
    intro x hx
    have hh : ¬ s.extendsWord x := fun ⟨_,hy⟩ => hx (p.side_balance s hy)
    simp [indicator,hh]
  rw [p.scan_eq _ _ hl,p.scan_eq _ _ hr,← p.action_mul,p.action_rank hf]
  unfold Side.intersect
  rw [Fintype.card_subtype,Fintype.card_subtype]
  simp [indicator,and_comm]

end Palette
end Xinghan.Boundary
