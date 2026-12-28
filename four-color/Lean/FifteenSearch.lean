import FifteenControl

/-!
完全有限的备选标记表。这里给出精确、可执行的保底程序。
后续的缩减不需要把某一份合法着色作为额外参数。
-/

namespace Xinghan.Marked

variable {E : Type} [DecidableEq E]

def dedup : List E → List E
  | [] => []
  | x::s => if x ∈ s then dedup s else x :: dedup s

@[simp]
theorem mem_dedup (s : List E) (x : E) : x ∈ dedup s ↔ x ∈ s := by
  induction s with
  | nil => simp [dedup]
  | cons y s ih =>
    rw [dedup]
    split
    next h =>
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun e => e.elim (fun r => r.symm ▸ h) id⟩
    simp [ih]

theorem dedup_nodup (s : List E) : (dedup s).Nodup := by
  induction s with
  | nil => simp [dedup]
  | cons x s ih =>
    rw [dedup]
    split
    · exact ih
    next h => simp [ih,h]

def names (fs : List (Star E)) := dedup (edges fs)

theorem names_cover (fs : List (Star E)) : Covers (names fs) fs := by
  intro v hv
  simpa [names] using edge_covers fs v hv

theorem names_nodup (fs : List (Star E)) : (names fs).Nodup := dedup_nodup _

def pool : List E → List (E → P)
  | [] => [bare]
  | x::s => (pool s).map (put x .z) ++ (pool s).map (put x .a) ++ (pool s).map (put x .b)

theorem pool_complete (s : List E) (d : E → P) : mask s d ∈ pool s := by
  induction s with
  | nil => simp [pool]; funext y; simp [mask,bare]
  | cons x s ih =>
    rw [mask_cons,pool]
    cases d x
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩))
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def findMark (s : List E) (fs : List (Star E)) :=
  (pool s).find? (fun d => decide (parity s fs d = 1))

theorem findMark_sound (s : List E) (hs : s.Nodup) (fs : List (Star E)) (hc : Covers s fs)
    {d : E → P} (h : findMark s fs = some d) : Z s fs d = 1 := by
  rw [← parity_eq s hs fs hc]
  unfold findMark at h
  have t := List.find?_some h
  exact of_decide_eq_true t

theorem findMark_iff (s : List E) (hs : s.Nodup) (fs : List (Star E)) (hc : Covers s fs) :
    (∃ d, findMark s fs = some d) ↔ ∃ c, Proper fs c := by
  rw [← marked_iff s hs fs hc]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,(bit_ne (Z_bit s hs fs hc d)).mpr (findMark_sound s hs fs hc h)⟩
  rintro ⟨d,hd⟩
  cases h : findMark s fs with
  | some e => exact ⟨e,rfl⟩
  | none =>
    have eq : parity s fs (mask s d) = 1 := by
      rw [parity_eq s hs fs hc,Z, read_congr s (test fs) (t := d) (by
        intro y hy; simp [mask,hy])]
      exact (bit_ne (Z_bit s hs fs hc d)).mp hd
    have t := List.find?_eq_none.mp h (mask s d) (pool_complete s d)
    simp [eq] at t

def build (fs : List (Star E)) := findMark (names fs) fs

theorem build_iff (fs : List (Star E)) :
    (∃ d, build fs = some d) ↔ ∃ c, Proper fs c :=
  findMark_iff _ (names_nodup fs) _ (names_cover fs)

theorem build_sound (fs : List (Star E)) {d : E → P} (h : build fs = some d) :
    Z (names fs) fs d = 1 :=
  findMark_sound _ (names_nodup fs) _ (names_cover fs) h

end Xinghan.Marked
