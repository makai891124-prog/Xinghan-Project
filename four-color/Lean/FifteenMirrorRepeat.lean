import FifteenMirrorForward

/-!
两条可能路径恰好来自所有虚线读数相同的非空段。两条路径都能回来的条件还要求长度为偶数，所以所有奇环的代表都可事先留空。
-/
namespace Xinghan.Marked.Mirror

open Q
variable {E : Type} {B : List (List (E × E))} {A : List (E × E)}
variable {f g h : E → P} {i j k : P} {e m t : E} {M : List E}
variable {D : List (E × Mark)}
variable {s L : List E} {ρ : Row E} {b c d : E → P}

theorem before_two {r : Mark} {p : Bool} :
    before i r=.two j p ↔ i=j ∧ ((r=.unit ∧ p=true) ∨ r=.two j (!p)) := by
  cases r with
  | unit => cases p <;> simp [before]
  | void => simp [before]
  | one x y => rw [before]; split <;> simp
  | two k q =>
    cases p <;> cases q <;> rw [before] <;> split <;> simp_all <;> grind only

theorem repeat_iff (i j : P) (s : List P) (p : Bool) :
    record (i::s)=.two j p ↔ (∀ k∈i::s, k=j) ∧ (p=true ↔ (i::s).length%2=1) := by
  induction s generalizing i p with
  | nil =>
    rw [record,before_two,record]
    cases p <;> simp
  | cons k s ih =>
    rw [record,before_two]
    have n := nonempty k s
    rw [ih]
    simp only [n,false_and,false_or,List.forall_mem_cons,List.length_cons]
    cases p <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true] <;> grind only

theorem free_iff (i : P) (s : List P) :
    Free (record (i::s)) ↔ (∀ k∈s, k=i) ∧ (i::s).length%2=0 := by
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨a,b⟩ := (repeat_iff ..).mp h
    have e := a i List.mem_cons_self
    refine ⟨fun k t => (a _ (List.mem_cons_of_mem _ t)).trans e.symm,?_⟩
    have z : (i::s).length%2≠1 := fun h => Bool.false_ne_true (b.mpr h)
    omega
  rintro ⟨a,b⟩
  exact ⟨i,(repeat_iff ..).mpr ⟨by simpa using a,by rw [b];decide⟩⟩

theorem len_letters (f : E → P) (A : List (E × E)) :
    (letters f A).length=A.length := by simp [letters,pins]

def level (f : E → P) (m : E) (A : List (E × E)) :=
  ∀ x∈pins A, f x=f m

theorem flat_repeat :
    Free (record (letters f ((e,m)::A))) ↔ level f m A ∧ ((e,m)::A).length%2=0 := by
  change Free (record (f m::letters f A)) ↔ _
  rw [free_iff,List.length_cons,len_letters,List.length_cons]
  simp [level,letters]

def Ready (B : List (List (E × E))) (f d : E → P) :=
  ∀ e m A, ((e,m)::A) ∈ B → ((e,m)::A).length%2=0 → level f m A → d e≠.z

theorem residual (B : List (List (E × E))) (f d : E → P) :
    Relays (tickets f B) d ↔ Ready B f d := by
  induction B with
  | nil => simp [Relays,tickets,Ready]
  | cons A B ih =>
    cases A with
    | nil => simpa [Ready,tickets] using ih
    | cons p A =>
      obtain ⟨e,m⟩ := p
      have t : Relays (tickets f (((e,m)::A)::B)) d ↔
          (Free (record (letters f ((e,m)::A))) → d e≠.z) ∧ Relays (tickets f B) d :=
        by simp [Relays,tickets]
      rw [t,ih,flat_repeat]
      unfold Ready
      simp only [List.mem_cons,List.cons.injEq,Prod.mk.injEq]
      grind only

end Xinghan.Marked.Mirror
