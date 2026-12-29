import FifteenMirrorRepeat

/-!
任意给定完美匹配。只在每条偶环上预放一点，所有奇环保持空白，随后只调整匹配上的点数。这一限制保留原问题的全部非零存在性。
-/
namespace Xinghan.Marked.Mirror

open Q
variable {E : Type} {B : List (List (E × E))} {A : List (E × E)}
variable {f g h : E → P} {i j k : P} {e m t : E} {M : List E}
variable {D : List (E × Mark)}
variable {s L : List E} {ρ : Row E} {b c d : E → P}

variable [DecidableEq E]

theorem window (l : Layout B) (d : E → P) :
    (∃ b, score (web B) (marked B d b)=1) ↔ ∃ f, Safe f B ∧ Ready B f d := by
  have criterion (f : E → P) : values B d f≠0 ↔ Safe f B ∧ Ready B f d := by
    rw [values,←exact_factor l,per_ring l,residual]
  constructor
  · rintro ⟨b,h⟩
    rw [forward_formula l] at h
    apply Classical.byContradiction
    intro no
    have z : values B d=fun _ => 0 := by
      funext f
      exact Classical.byContradiction (fun u => no ⟨f,(criterion f).mp u⟩)
    rw [z,read_zero] at h
    exact one_nz h.symm
  rintro ⟨f,u,v⟩
  apply Classical.byContradiction
  intro no
  have z (b : E → P) : read (matching B) (values B d) b=0 := by
    rw [←forward_formula l]
    exact Classical.byContradiction (fun a => no ⟨b,
      (bit_ne (Z_bit _ (names_nodup _) _ (names_cover _) _)).mp a⟩)
  have t := read_separates _ (show (matching B).Nodup from dedup_nodup _) _ z f
  rw [agree_values] at t
  exact (criterion f).mpr ⟨u,v⟩ t

def CoversEven (B : List (List (E × E))) (d : E → P) :=
  ∀ e m A, ((e,m)::A)∈B → ((e,m)::A).length%2=0 → d e≠.z

theorem preserve_all (l : Layout B) (u : CoversEven B d) :
    (∃ b, score (web B) (marked B d b)=1) ↔ ∃ c, score (web B) c=1 := by
  rw [window l,restore l]
  exact ⟨fun ⟨f,a,_⟩ => ⟨f,a⟩,
    fun ⟨f,a⟩ => ⟨f,a,fun e m A t h _ => u e m A t h⟩⟩

def anchors : List (List (E × E)) → List E
  | [] => []
  | []::B => anchors B
  | ((e,m)::A)::B =>
      if ((e,m)::A).length%2=0 then e::anchors B else anchors B

omit [DecidableEq E] in
theorem in_anchors (B : List (List (E × E))) (x : E) :
    x∈anchors B ↔ ∃ m A, ((x,m)::A)∈B ∧ ((x,m)::A).length%2=0 := by
  induction B with
  | nil => simp [anchors]
  | cons A B ih =>
    cases A with
    | nil => simpa [anchors] using ih
    | cons p A =>
      obtain ⟨e,m⟩ := p
      rw [anchors]
      split <;> simp only [List.mem_cons,ih,List.cons.injEq,Prod.mk.injEq] <;> grind only

omit [DecidableEq E] in
theorem seated (B : List (List (E × E))) : anchors B⊆chairs B := by
  induction B with
  | nil => exact List.Subset.refl _
  | cons A B ih =>
    cases A with
    | nil => exact ih
    | cons p A =>
      obtain ⟨e,m⟩ := p
      rw [anchors]
      change _ ⊆ e::chairs B
      split
      · exact List.cons_subset_cons e ih
      exact fun _ t => List.mem_cons_of_mem _ (ih t)

def standard (B : List (List (E × E))) (x : E) := if x∈anchors B then P.a else P.z

theorem covers (B : List (List (E × E))) : CoversEven B (standard B) := by
  intro e m A t h
  have v := (in_anchors B e).mpr ⟨m,A,t,h⟩
  simp [standard,v]

theorem held (l : Layout B) (b : E → P) (x : E) (t : x∈ribs B) :
    marked B (standard B) b x=standard B x := by
  have h : x∉matching B := fun u => l.2 x t ((mem_dedup ..).mp u)
  rw [marked,off_mark _ h]
  by_cases u : x∈chairs B
  · exact painted ((seats B).nodup l.1) _ u _
  rw [unpaint _ u,standard,ite_eq_right (fun y => u (seated _ y))]

end Xinghan.Marked.Mirror
