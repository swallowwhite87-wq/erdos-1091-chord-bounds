import Init

/-!
# A diamond expansion of an odd wheel
Lean 4.28.0, core only. Edges are stored once, in a fixed orientation.
A cycle is an injective adjacency-preserving map from the cyclically ordered
indices Fin m (m ≥ 3). Its chords are counted by induced edges minus m.
No graph property of the constructed family is an input to the main result.
-/
namespace Wheel
noncomputable section
open Classical
set_option maxHeartbeats 2400000


variable {n m : Nat}

def step (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

def back (i : Fin n) : Fin n :=
  if h : i.val = 0 then ⟨n-1,by omega⟩ else ⟨i.val-1,by omega⟩

@[simp] theorem step_back (i : Fin n) : step (back i) = i := by
  apply Fin.ext; unfold step back; split <;> simp only <;> split <;> simp_all <;> omega

@[simp] theorem back_step (i : Fin n) : back (step i) = i := by
  apply Fin.ext; unfold back step; split <;> simp only <;> split <;> simp_all <;> omega

theorem step_ne (hn : 3 ≤ n) (i : Fin n) : step i ≠ i := by
  intro e; have := congrArg Fin.val e; unfold step at this; split at this <;> simp at this <;> omega

theorem twice_ne (hn : 3 ≤ n) (i : Fin n) : step (step i) ≠ i := by
  intro e
  have h : step i = back i := by simpa using congrArg back e
  have := congrArg Fin.val h
  unfold step back at this
  split at this <;> split at this <;> simp at this <;> omega

theorem propagate (P : Fin n → Prop) (h : ∀ i, P i → P (step i))
    (i : Fin n) (hi : P i) (j : Fin n) : P j := by
  have reach : ∀ k : Nat, ∀ a b : Fin n, P a →
      (a.val + k = b.val ∨ a.val + k = b.val + n) → P b := by
    intro k
    induction k with
    | zero =>
      intro a b ha e
      have : a = b := Fin.ext (by omega)
      exact this ▸ ha
    | succ k ih =>
      intro a b ha e
      apply ih (step a) b (h a ha)
      unfold step; split <;> simp only <;> omega
  exact reach (if i.val ≤ j.val then j.val-i.val else j.val+n-i.val) i j hi (by split <;> omega)

def tot (f : Fin n → Nat) := (List.ofFn f).sum
@[simp] theorem tzero (f : Fin 0 → Nat) : tot f = 0 := by simp [tot]
theorem tsucc (f : Fin (n+1) → Nat) : tot f = f 0 + tot (fun i : Fin n => f i.succ) := by
  simp [tot,List.ofFn_succ]
theorem tconst (k : Nat) : tot (fun _ : Fin n => k) = n*k := by
  induction n with
  | zero => simp
  | succ n ih => rw [tsucc]; simp only [ih,Nat.succ_mul]; omega
theorem tadd (f g : Fin n → Nat) :
    tot (fun i => f i + g i) = tot f + tot g := by
  induction n with
  | zero => simp
  | succ n ih => rw [tsucc,tsucc f,tsucc g,ih]; omega
theorem tswap (f : Fin n → Fin m → Nat) :
    tot (fun i => tot (f i)) = tot (fun j => tot (fun i => f i j)) := by
  induction n with
  | zero => simp [tconst]
  | succ n ih =>
    rw [tsucc, ih (fun i j => f i.succ j)]
    simp only [tsucc (n:=n),tadd]
theorem tle {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) : tot f ≤ tot g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tsucc,tsucc g]
    exact Nat.add_le_add (h 0) (ih (f:=fun i => f i.succ) (g:=fun i => g i.succ) (fun i => h _))
theorem teq {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) (e : tot f = tot g) :
    ∀ i, f i = g i := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [tsucc,tsucc g] at e
    have le : ∀ i : Fin n, f i.succ ≤ g i.succ := fun i => h _
    have := tle le; have := h 0
    exact Fin.forall_fin_succ.mpr ⟨by omega, ih le (by omega)⟩

def bit (p : Prop) : Nat := if p then 1 else 0
@[simp] theorem bt {p : Prop} (h : p) : bit p = 1 := if_pos h
@[simp] theorem bf {p : Prop} (h : ¬p) : bit p = 0 := if_neg h
theorem tone (a : Fin n) : tot (fun i => bit (i = a)) = 1 := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    cases a using Fin.cases with
    | zero =>
      have ne (i : Fin n) : i.succ ≠ 0 := by simp [Fin.ext_iff]
      rw [tsucc]; simp [ne,tconst]
    | succ i =>
      have ne : (0 : Fin (n+1)) ≠ i.succ := by simp [Fin.ext_iff]
      rw [tsucc]; simp [ne,ih]


inductive V (n : Nat) where
  | v
  | x (i : Fin n)
  | y (i : Fin n)
  | a (i : Fin n)
  | b (i : Fin n)
  deriving DecidableEq, Repr
open V

/-- Each of the seven types of edge is listed once per rim index. -/
def arc : V n → V n → Prop
  | x i, x j => step i = j
  | x i, y j | y i, a j | y i, b j | a i, b j => i = j
  | v, a _ | v, b _ => True
  | _, _ => False
def adj (p q : V n) := arc p q ∨ arc q p

theorem asymm (hn : 5 ≤ n) (p q : V n) : arc p q → ¬ arc q p := by
  cases p <;> cases q <;> simp [arc]
  intro e f
  subst_vars
  exact twice_ne (by omega) _ e

def weight (w : V n → Nat) : Nat :=
  w v + tot (fun i => w (x i) + (w (a i) + w (b i) + w (y i)))

theorem delta (p : V n) : weight (fun q => bit (q = p)) = 1 := by
  cases p <;> simp [weight,tconst,tone]

theorem wswap (w : V n → Fin m → Nat) :
    weight (fun p => tot (w p)) = tot (fun j => weight (fun p => w p j)) := by
  unfold weight
  rw [tadd (fun j => w v j)]
  congr 1
  rw [tswap (fun j i => w (x i) j + (w (a i) j + w (b i) j + w (y i) j))]
  simp only [tadd]

def used (f : Fin m → V n) (p : V n) := ∃ j, f j = p
theorem volume {f : Fin m → V n} (hf : Function.Injective f) :
    weight (fun p => bit (used f p)) = m := by
  have e (p : V n) : bit (used f p) = tot (fun j => bit (p = f j)) := by
    by_cases h : used f p
    · rw [bt h]
      obtain ⟨i,rfl⟩ := h
      have he (j : Fin m) : (f i = f j) = (j = i) := propext ⟨fun e => (hf e).symm, by rintro rfl; rfl⟩
      simp only [he, tone]
    · have he (j : Fin m) : p ≠ f j := fun hj => h ⟨j,hj.symm⟩
      simp [h,he,tconst]
  simp only [e]
  rw [wswap (fun p j => bit (p = f j))]
  simp [delta,tconst]

structure Cycle (n m : Nat) where
  size : 3 ≤ m
  atV : Fin m → V n
  inj : Function.Injective atV
  walk : ∀ i, adj (atV i) (atV (step i))

def inside (i : Fin n) (p : V n) := p = a i ∨ p = b i ∨ p = y i
theorem cross {i : Fin n} {p q : V n} (e : adj p q)
    (hp : inside i p) (hq : ¬inside i q) : q = v ∨ (p = y i ∧ q = x i) := by
  rcases hp with rfl|rfl|rfl <;> cases q <;> simp_all [adj,arc,inside] <;> grind

theorem leave {P : Fin m → Prop} {j k : Fin m} (hj : P j) (hk : ¬P k) :
    ∃ r, P r ∧ ¬P (step r) := by
  apply Classical.byContradiction; intro h
  exact hk (propagate P (fun i hi => Classical.byContradiction (fun h' => h ⟨i,hi,h'⟩)) j hj k)


namespace Cycle
variable (C : Cycle n m)
def live (i : Fin n) := ∃ t, inside i (C.atV t)
def onV := used C.atV

/-- Every cut crossed by a cycle is crossed in both directions.
Away from the hub a branch has only one exit, y_i--x_i. -/
theorem through (i : Fin n) (hi : C.live i) (ho : ∃ k, ¬ inside i (C.atV k)) :
    ∃ t, C.atV t = v ∧ (inside i (C.atV (back t)) ∨ inside i (C.atV (step t))) := by
  obtain ⟨j,hj⟩ := hi
  obtain ⟨k,hk⟩ := ho
  obtain ⟨r,hr,hr'⟩ := leave (P:=fun t => inside i (C.atV t)) hj hk
  obtain ⟨s,hs,hs'⟩ := leave (P:=fun t => ¬inside i (C.atV t)) hk (not_not.mpr hj)
  have hsi := not_not.mp hs'
  rcases cross (C.walk r) hr hr' with h|⟨h1,h2⟩
  · exact ⟨step r,h,Or.inl (by simpa)⟩
  rcases cross (Or.symm (C.walk s)) hsi hs with h|⟨h3,h4⟩
  · exact ⟨s,h,Or.inr hsi⟩
  have rs := C.inj (h2.trans h4.symm)
  subst s
  exact False.elim (twice_ne C.size r (C.inj (h3.trans h1.symm)))

def idx (d : Fin n) : V n → Fin n
  | v => d
  | x i | a i | b i | y i => i
theorem pick {i d : Fin n} {p : V n} (hp : inside i p) : i = idx d p := by
  rcases hp with rfl|rfl|rfl <;> rfl

theorem cover (d : Fin n) : ∃ i j : Fin n, ∀ k, C.live k → k = i ∨ k = j := by
  by_cases hv : C.onV v
  · obtain ⟨t,ht⟩ := hv
    refine ⟨idx d (C.atV (back t)),idx d (C.atV (step t)),?_⟩
    intro k hk
    obtain ⟨s,hs,h⟩ := C.through k hk ⟨t,by simp [ht, inside]⟩
    have : s = t := C.inj (hs.trans ht.symm)
    subst s
    exact h.imp (fun a => pick a) (fun a => pick a)
  · let t : Fin m := ⟨0,by have := C.size; omega⟩
    refine ⟨idx d (C.atV t),d,?_⟩
    intro k hk
    by_cases ht : inside k (C.atV t)
    · exact Or.inl (pick ht)
    obtain ⟨s,hs,_⟩ := C.through k hk ⟨t,ht⟩
    exact False.elim (hv ⟨s,hs⟩)

theorem few (hn : 5 ≤ n) : tot (fun i => bit (C.live i)) ≤ 2 := by
  obtain ⟨r,s,h⟩ := C.cover ⟨0,by omega⟩
  have hle : ∀ i, bit (C.live i) ≤ bit (i = r) + bit (i = s) := by
    intro i
    by_cases he : C.live i
    · rw [bt he]; rcases h i he with e|e <;> simp [e] <;> omega
    · simp [he]
  have := tle hle
  rw [tadd, tone,tone] at this
  exact this
end Cycle


/-- Sum over the canonical oriented edges. -/
def edgeWeight (w : V n → V n → Nat) :=
  tot (fun i : Fin n => w (x i) (x (step i)) +
      (w (x i) (y i) + w (y i) (a i) + w (y i) (b i) + w (a i) (b i) +
       w v (a i) + w v (b i)))

theorem pairDelta (i : Fin n) (P : Fin n → Prop) :
    tot (fun j => bit (j = i ∧ P j)) = bit (P i) := by
  by_cases h : P i
  · have e (j : Fin n) : (j = i ∧ P j) = (j = i) := by grind
    simp only [e, tone,bt h]
  · have e (j : Fin n) : ¬ (j = i ∧ P j) := by grind
    simp [h,e,tconst]

theorem edgeDelta (p q : V n) :
    edgeWeight (fun u w => bit (u = p ∧ w = q)) = bit (arc p q) := by
  cases p <;> cases q <;> simp [edgeWeight,arc,tone,tconst,pairDelta]

def induced (S : V n → Prop) := edgeWeight (fun u w => bit (S u ∧ S w))

theorem order (n : Nat) : weight (n:=n) (fun _ => 1) = 4*n+1 := by
  simp [weight,tconst]; omega
theorem size (n : Nat) : edgeWeight (n:=n) (fun _ _ => 1) = 7*n := by
  simp [edgeWeight,tconst]; omega

def armV (S : V n → Prop) (i : Fin n) := bit (S (a i)) + bit (S (b i)) + bit (S (y i))
def armE (S : V n → Prop) (i : Fin n) :=
  bit (S (x i) ∧ S (y i)) + bit (S (y i) ∧ S (a i)) +
  bit (S (y i) ∧ S (b i)) + bit (S (a i) ∧ S (b i)) +
  bit (S v ∧ S (a i)) + bit (S v ∧ S (b i))
def rimV (S : V n → Prop) (i : Fin n) := bit (S (x i))
def rimE (S : V n → Prop) (i : Fin n) := bit (S (x i) ∧ S (x (step i)))

theorem splitE (S : V n → Prop) : induced S = tot (rimE S) + tot (armE S) :=
  tadd (rimE S) (armE S)
theorem splitV (S : V n → Prop) :
    weight (fun p => bit (S p)) = bit (S v) + (tot (rimV S) + tot (armV S)) := by
  exact congrArg (bit (S v) + ·) (tadd (rimV S) (armV S))

theorem rim_le (S : V n → Prop) (i : Fin n) : rimE S i ≤ rimV S i := by
  unfold rimE rimV bit; split <;> split <;> grind

theorem rim_full (S : V n → Prop) (h : tot (rimE S) = tot (rimV S))
    (hpos : ∃ i, S (x i)) : tot (rimV S) = n := by
  have hstep (i : Fin n) (hi : S (x i)) : S (x (step i)) := by
    have he := teq (rim_le S) h i
    apply Classical.byContradiction; intro hn
    simp [rimE,rimV,hi,hn] at he
  obtain ⟨i,hi⟩ := hpos
  have hfull := propagate (fun j => S (x j)) hstep i hi
  have e : rimV S = fun _ => 1 := funext (fun j => bt (hfull j))
  rw [e,tconst,Nat.mul_one]

namespace Cycle
variable (C : Cycle n m)

theorem lives (i : Fin n) :
    C.live i ↔ C.onV (a i) ∨ C.onV (b i) ∨ C.onV (y i) := by
  simp only [live,inside,onV,used,exists_or]

def bonus (i : Fin n) := bit (C.live i) + bit (C.live i) + bit (C.live i)
theorem local_bound (i : Fin n) :
    armE C.onV i ≤ armV C.onV i + C.bonus i ∧
    (armE C.onV i = armV C.onV i + C.bonus i →
       armV C.onV i = C.bonus i ∧ (C.live i → C.onV (x i))) ∧
    (¬C.onV v → armE C.onV i ≤ armV C.onV i + bit (C.live i)) := by
  unfold bonus
  rw [C.lives i]
  by_cases ha : C.onV (a i) <;> by_cases hb : C.onV (b i) <;>
    by_cases hy : C.onV (y i) <;> by_cases hx : C.onV (x i) <;> by_cases hv : C.onV v <;>
    simp [armV,armE,ha,hb,hy,hx,hv]


def chords := induced C.onV - m

theorem bounds (hn : 5 ≤ n) (odd : n % 2 = 1) :
    C.chords ≤ 5 ∧ (m % 2 = 1 → C.chords ≤ 4) := by
  have hE := splitE C.onV
  have hV := splitV C.onV
  have hv : weight (fun p => bit (C.onV p)) = m := volume C.inj
  have hr := tle (rim_le C.onV)
  have hb := C.few hn
  unfold chords
  by_cases hub : C.onV v
  · rw [bt hub] at hV
    have hle := fun i => (C.local_bound i).1
    have ta := tle hle
    rw [tadd] at ta
    have hb3 : tot C.bonus ≤ 6 := by
      unfold bonus
      rw [tadd,tadd]
      omega
    refine ⟨by omega, ?_⟩
    intro hm
    apply Classical.byContradiction; intro hbad
    have ra : tot (rimE C.onV) = tot (rimV C.onV) := by omega
    have sa : tot (armE C.onV) = tot (fun i => armV C.onV i + C.bonus i) := by
      rw [tadd]; omega
    have ea := teq hle sa
    have vol : tot (armV C.onV) = tot C.bonus := by
      exact congrArg tot (funext (fun i => ((C.local_bound i).2.1 (ea i)).1))
    have live_one : ∃ i, C.live i := by
      apply Classical.byContradiction; intro hnone
      have hn' : ∀ i, ¬C.live i := fun i hi => hnone ⟨i,hi⟩
      have hz : tot C.bonus = 0 := by unfold bonus; simp [hn',tconst]
      omega
    obtain ⟨i,hi⟩ := live_one
    have ri := rim_full C.onV ra ⟨i,((C.local_bound i).2.1 (ea i)).2 hi⟩
    omega
  · have ta := tle (fun i => (C.local_bound i).2.2 hub)
    rw [tadd] at ta
    constructor <;> intros <;> omega
end Cycle


/-! ## Colouring and criticality -/
def sym {α : Type} (H : α → α → Prop) := ∀ ⦃p q⦄, H p q → H q p
def Proper {α : Type} (H : α → α → Prop) (k : Nat) :=
  ∃ c : α → Fin k, ∀ ⦃p q⦄, H p q → c p ≠ c q

theorem third {p q r s : Fin 3} (h : p ≠ q) (hr : p ≠ r) (hr' : q ≠ r)
    (hs : p ≠ s) (hs' : q ≠ s) : r = s := by omega

theorem noThree (hn : 5 ≤ n) (odd : n % 2 = 1) : ¬Proper (@adj n) 3 := by
  rintro ⟨c,h⟩
  have eq (i : Fin n) : c (y i) = c v :=
    third (p:=c (a i)) (q:=c (b i))
      (h (Or.inl (show arc (a i) (b i) from rfl)))
      (h (Or.inr (show arc (y i) (a i) from rfl)))
      (h (Or.inr (show arc (y i) (b i) from rfl)))
      (h (Or.inr (show arc v (a i) from trivial)))
      (h (Or.inr (show arc v (b i) from trivial)))
  have nz (i : Fin n) : c (x i) ≠ c v := by
    rw [←eq i]; exact h (Or.inl (show arc (x i) (y i) from rfl))
  have diff (i : Fin n) : c (x i) ≠ c (x (step i)) :=
    h (Or.inl (show arc (x i) (x (step i)) from rfl))
  let z : Fin n := ⟨0,by omega⟩
  let P (i : Fin n) := (i.val % 2 = 0 ↔ c (x i) = c (x z))
  have flip (i : Fin n) : c (x (step i)) = c (x z) ↔ c (x i) ≠ c (x z) := by
    constructor
    · intro e; rw [←e]; exact diff i
    · intro e
      exact third (nz i) (diff i) (Ne.symm (nz _)) e (Ne.symm (nz z))
  have reach (i : Fin n) : P i := by
    refine propagate P ?_ z (by simp [P,z]) i
    intro j hj
    by_cases h : j.val + 1 < n
    · unfold P at *
      rw [flip]
      have hs : (step j).val = j.val + 1 := by simp [step,h]
      omega
    · have e : step j = z := by simp [step,h,z]
      rw [e]; simp [P,z]
  let l : Fin n := ⟨n-1,by omega⟩
  have e : step l = z := by
    have h : ¬l.val + 1 < n := by dsimp [l]; omega
    simp [step,h,z]
  have hlast := (reach l).mp (by simp [l]; omega)
  exact diff l (by rw [e]; exact hlast)

theorem adjSym : sym (@adj n) := fun _ _ => Or.symm
theorem irrefl (hn : 5 ≤ n) (p : V n) : ¬adj p p := by
  rintro (h|h) <;> exact asymm hn p p h h

theorem neigh (u : V n) (hu : u ≠ v) :
    ∃ r s t, ∀ w, adj u w → w = r ∨ w = s ∨ w = t := by
  cases u with
  | v => contradiction
  | a i =>
    refine ⟨v,b i,y i,?_⟩; intro w; cases w <;> simp [adj,arc] <;> grind
  | b i =>
    refine ⟨v,a i,y i,?_⟩; intro w; cases w <;> simp [adj,arc] <;> grind
  | y i =>
    refine ⟨x i,a i,b i,?_⟩; intro w; cases w <;> simp [adj,arc] <;> grind
  | x i =>
    refine ⟨x (back i),x (step i),y i,?_⟩
    intro w; cases w <;> simp [adj,arc]
    · rintro (rfl|h)
      · exact Or.inr rfl
      · exact Or.inl (by simpa using congrArg back h)
    · exact Eq.symm


def Sub (H G : V n → V n → Prop) := ∀ ⦃p q⦄, H p q → G p q
def Strict (H : V n → V n → Prop) := sym H ∧ Sub H adj ∧ H ≠ adj
def Deg2 (H : V n → V n → Prop) :=
  ∀ S : V n → Prop, (∃ u, S u) → ∃ u, S u ∧
     ∃ r s, ∀ w, S w → H u w → w = r ∨ w = s

theorem spread (S : V n → Prop)
    (closed : ∀ u, S u → u ≠ v → ∀ w, adj u w → S w)
    (seed : ∃ p, S p ∧ p ≠ v) : ∀ p, S p := by
  have ay (i : Fin n) (h : S (a i)) : S (y i) :=
    closed _ h (by simp) _ (Or.inr rfl)
  have by' (i : Fin n) (h : S (b i)) : S (y i) :=
    closed _ h (by simp) _ (Or.inr rfl)
  have yx (i : Fin n) (h : S (y i)) : S (x i) :=
    closed _ h (by simp) _ (Or.inr rfl)
  have start : ∃ i, S (x i) := by
    obtain ⟨p,h,hp⟩ := seed
    cases p with
    | v => contradiction
    | x i => exact ⟨i,h⟩
    | y i => exact ⟨i,yx i h⟩
    | a i => exact ⟨i,yx i (ay i h)⟩
    | b i => exact ⟨i,yx i (by' i h)⟩
  obtain ⟨i,hi⟩ := start
  have hx : ∀ j, S (x j) :=
    propagate (fun j => S (x j)) (fun j h => closed _ h (by simp) _ (Or.inl rfl)) i hi
  have hy (j : Fin n) : S (y j) := closed _ (hx j) (by simp) _ (Or.inl rfl)
  have ha (j : Fin n) : S (a j) := closed _ (hy j) (by simp) _ (Or.inl rfl)
  intro p
  cases p with
  | v => exact closed _ (ha i) (by simp) _ (Or.inr trivial)
  | a j => exact ha j
  | b j => exact closed _ (hy j) (by simp) _ (Or.inl rfl)
  | y j => exact hy j
  | x j => exact hx j

theorem degenerate (hn : 5 ≤ n) {H : V n → V n → Prop} (st : Strict H) : Deg2 H := by
  obtain ⟨symH,sub,ne⟩ := st
  intro S ex
  apply Classical.byContradiction; intro bad
  have forced (u : V n) (hu : S u) (nv : u ≠ v) (w : V n) (e : adj u w) :
      S w ∧ H u w := by
    obtain ⟨r,s,t,cover⟩ := neigh u nv
    apply Classical.byContradiction; intro lost
    have avoid (q : V n) (sq : S q) (hq : H u q) : q ≠ w := by
      rintro rfl; exact lost ⟨sq,hq⟩
    apply bad
    refine ⟨u,hu,?_⟩
    rcases cover w e with h|h|h
    · refine ⟨s,t,fun q sq hq => ?_⟩
      have := cover q (sub hq); have := avoid q sq hq; grind
    · refine ⟨r,t,fun q sq hq => ?_⟩
      have := cover q (sub hq); have := avoid q sq hq; grind
    · refine ⟨r,s,fun q sq hq => ?_⟩
      have := cover q (sub hq); have := avoid q sq hq; grind
  have seed : ∃ p, S p ∧ p ≠ v := by
    apply Classical.byContradiction; intro no
    obtain ⟨p,hp⟩ := ex
    apply bad
    exact ⟨p,hp,v,v,fun w hw _ => Or.inl (Classical.byContradiction (fun h => no ⟨w,hw,h⟩))⟩
  have allS := spread S (fun p hp nv q e => (forced p hp nv q e).1) seed
  apply ne
  funext p q; apply propext; refine ⟨fun h => sub h,?_⟩
  intro e
  by_cases h : p = v
  · have nq : q ≠ v := by rintro rfl; subst p; exact irrefl hn v e
    exact symH (forced q (allS q) nq p (adjSym e)).2
  exact (forced p (allS p) h q e).2


def vertices (n : Nat) : List (V n) :=
  v :: (List.finRange n).flatMap (fun i => [x i,y i,a i,b i])

theorem memV (p : V n) : p ∈ vertices n := by
  cases p <;> simp [vertices,List.mem_flatMap,List.mem_finRange] <;> grind

theorem spare (r s : Fin 3) : ∃ k : Fin 3, k ≠ r ∧ k ≠ s := by
  revert r s; decide

theorem greedy {H : V n → V n → Prop} (hs : sym H) (ir : ∀ p, ¬ H p p)
    (deg : Deg2 H) (l : List (V n)) :
    ∃ c : V n → Fin 3, ∀ p ∈ l, ∀ q ∈ l, H p q → c p ≠ c q := by
  by_cases h : ∃ p, p ∈ l
  · obtain ⟨p,hp,r,s,cov⟩ := deg (fun u => u ∈ l) h
    have shorter : (l.erase p).length < l.length := by
      rw [List.length_erase_of_mem hp]
      have pos := List.length_pos_of_mem hp
      omega
    obtain ⟨c,hc⟩ := greedy hs ir deg (l.erase p)
    obtain ⟨k,hk,hk'⟩ := spare (c r) (c s)
    have fresh (q : V n) (hq : q ∈ l) (e : H p q) : k ≠ c q := by
      rcases cov q hq e with rfl|rfl <;> assumption
    refine ⟨fun u => if u = p then k else c u,?_⟩
    intro u hu w hw e
    by_cases h1 : u = p <;> by_cases h2 : w = p
    · subst u; subst w; exact False.elim (ir p e)
    · subst u; simpa [h2] using fresh w hw e
    · subst w; simpa [h1] using (fresh u hu (hs e)).symm
    · simp only [if_neg h1,if_neg h2]
      exact hc u ((List.mem_erase_of_ne h1).mpr hu) w ((List.mem_erase_of_ne h2).mpr hw) e
  · exact ⟨fun _ => 0,fun u hu => False.elim (h ⟨u,hu⟩)⟩
termination_by l.length

theorem subThree (hn : 5 ≤ n) {H : V n → V n → Prop} (st : Strict H) : Proper H 3 := by
  obtain ⟨c,hc⟩ := greedy st.1 (fun p e => irrefl hn p (st.2.1 e)) (degenerate hn st) (vertices n)
  exact ⟨c,fun p q => hc p (memV p) q (memV q)⟩

def dropVertex (w : V n) (p q : V n) := adj p q ∧ p ≠ w ∧ q ≠ w
theorem dropColor {w u : V n} (hn : 5 ≤ n) (e : adj w u) : Proper (dropVertex w) 3 := by
  apply subThree hn
  refine ⟨fun _ _ h => ⟨adjSym h.1,h.2.2,h.2.1⟩, fun _ _ h => h.1,?_⟩
  intro eq
  have he : dropVertex w w u := by rw [eq]; exact e
  exact he.2.1 rfl

theorem four (hn : 5 ≤ n) : Proper (@adj n) 4 := by
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨c,hc⟩ := dropColor (w:=v) (u:=a i) hn (Or.inl trivial)
  refine ⟨fun p => if p = v then (⟨3,by decide⟩ : Fin 4) else (c p).castSucc,?_⟩
  intro p q e
  dsimp only
  split <;> split
  · subst_vars; exact False.elim (irrefl hn _ e)
  · intro eq; have := congrArg Fin.val eq; simp at this; omega
  · intro eq; have := congrArg Fin.val eq; simp at this; omega
  · intro eq
    exact hc (show dropVertex v p q from ⟨e,by assumption,by assumption⟩)
      (Fin.ext (congrArg (@Fin.val 4) eq))

def K4Free (n : Nat) :=
  ¬ ∃ f : Fin 4 → V n, ∀ i j, i ≠ j → adj (f i) (f j)
theorem noK4 (hn : 5 ≤ n) : K4Free n := by
  rintro ⟨f,hf⟩
  let t : Fin n := ⟨0,by omega⟩
  have missing : ∃ w u : V n, adj w u ∧ ∀ i, f i ≠ w := by
    by_cases hv : ∃ i, f i = v
    · obtain ⟨i,hi⟩ := hv
      refine ⟨x t,y t,Or.inl rfl,?_⟩
      intro j hj
      by_cases e : i = j
      · subst j; simp [hi] at hj
      · have := hf i j e; simp [hi,hj,adj,arc] at this
    · exact ⟨v,a t,Or.inl trivial,fun i h => hv ⟨i,h⟩⟩
  obtain ⟨w,u,e,h⟩ := missing
  obtain ⟨c,hc⟩ := dropColor hn e
  have d (i j : Fin 4) (ne : i ≠ j) : c (f i) ≠ c (f j) :=
    hc (show dropVertex w (f i) (f j) from ⟨hf i j ne,h i,h j⟩)
  exact d 2 3 (by decide) (third (d 0 1 (by decide)) (d 0 2 (by decide)) (d 1 2 (by decide))
      (d 0 3 (by decide)) (d 1 3 (by decide)))


/-! ## Equality witnesses for both bounds -/
/-- r is the last rim index visited, so r=1 or r=n-1 in the applications. -/
def tour (r : Fin n) (j : Fin (r.val+8)) : V n :=
  let z : Fin n := ⟨0,Nat.zero_lt_of_lt r.isLt⟩
  if j.val = 0 then v
  else if j.val = 1 then a z
  else if j.val = 2 then b z
  else if j.val = 3 then y z
  else if h : j.val ≤ r.val + 4 then x ⟨j.val-4,by omega⟩
  else if j.val = r.val+5 then y r
  else if j.val = r.val+6 then b r
  else a r

theorem tour_inj (r : Fin n) (hr : 0 < r.val) : Function.Injective (tour r) := by
  intro j k e
  simp only [tour] at e
  split at e <;> repeat' first | split at e | contradiction
  all_goals simp [Fin.ext_iff] at e <;> apply Fin.ext <;> omega

theorem tour_adj (r : Fin n) (hr : 0 < r.val) (j : Fin (r.val+8)) :
    adj (tour r j) (tour r (step j)) := by
  have hj : j.val < r.val + 8 := j.isLt
  have hstep : (step j).val = j.val + 1 ∨
      (j.val = r.val+7 ∧ (step j).val = 0) := by
    by_cases e : j.val+1 < r.val+8
    · left; simp [step,e]
    · right; exact ⟨by omega, by simp [step,e]⟩
  simp only [tour]
  repeat' first | split | contradiction
  all_goals first | omega | simp [adj,arc,Fin.ext_iff]
  all_goals first | omega | (
    left
    have h : j.val-4+1 < n := by omega
    have z : ∀ (t : Fin n), t.val+1 < n → (step t).val = t.val+1 := by
      intro t ht; simp [step,ht]
    rw [z _ h]; simp only; omega)

def tourCycle (r : Fin n) (hr : 0 < r.val) : Cycle n (r.val+8) :=
  ⟨by omega,tour r,tour_inj r hr,tour_adj r hr⟩

theorem total_one (i : Fin n) (f : Fin n → Nat) (h : 1 ≤ f i) : 1 ≤ tot f := by
  have ub (j : Fin n) : bit (j = i) ≤ f j := by
    by_cases e : j = i
    · subst j; rw [bt rfl]; exact h
    · rw [bf e]; omega
  simpa only [tone] using tle ub

theorem two_arms (r : Fin n) (hr : 0 < r.val) :
    12 ≤ tot (armE (tourCycle r hr).onV) := by
  let z : Fin n := ⟨0,Nat.zero_lt_of_lt r.isLt⟩
  let S := (tourCycle r hr).onV
  have mem (i : Nat) (hi : i < r.val+8) : S (tour r ⟨i,hi⟩) := ⟨⟨i,hi⟩,rfl⟩
  have hv : S v := mem 0 (by omega)
  have ha : S (a z) := mem 1 (by omega)
  have hb : S (b z) := mem 2 (by omega)
  have hy : S (y z) := mem 3 (by omega)
  have hx : S (x z) := by simpa [tour,z] using mem 4 (by omega)
  have hxr : S (x r) := by simpa [tour] using mem (r.val+4) (by omega)
  have hyr : S (y r) := by simpa [tour] using mem (r.val+5) (by omega)
  have hbr : S (b r) := by simpa [tour] using mem (r.val+6) (by omega)
  have har : S (a r) := by simpa [tour] using mem (r.val+7) (by omega)
  have nz : r ≠ z := by simp [Fin.ext_iff,z]; omega
  have le (j : Fin n) :
      (bit (j=z) + bit (j=r)) * 6 ≤ armE S j := by
    by_cases e : j=z
    · subst j; simp [Ne.symm nz,armE,ha,hb,hy,hx,hv]
    by_cases f : j=r
    · subst j; simp [nz,armE,har,hbr,hyr,hxr,hv]
    simp [e,f]
  have mul6 {k : Nat} (f : Fin k → Nat) : tot (fun i => f i * 6) = tot f * 6 := by
    induction k with
    | zero => simp
    | succ k ih => rw [tsucc,tsucc f,Nat.add_mul,ih]
  have := tle le
  rw [mul6,tadd,tone,tone] at this
  exact this

theorem inRim (r : Fin n) (hr : 0 < r.val) (i : Fin n) (hi : i.val ≤ r.val) :
    (tourCycle r hr).onV (x i) := by
  refine ⟨⟨i.val+4,by omega⟩,?_⟩
  simp [tourCycle,tour,hi]

theorem oddWitness (hn : 5 ≤ n) (ho : n % 2 = 1) :
    ∃ C : Cycle n 9, C.chords = 4 := by
  let r : Fin n := ⟨1,by omega⟩
  let z : Fin n := ⟨0,by omega⟩
  let C : Cycle n 9 := tourCycle r (by simp [r])
  refine ⟨C,?_⟩
  have ha : 12 ≤ tot (armE C.onV) := two_arms r (by simp [r])
  have h0 : C.onV (x z) := inRim r (by simp [r]) z (by simp [z,r])
  have h1 : C.onV (x r) := inRim r (by simp [r]) r (by omega)
  have e : step z = r := by
    have h : z.val + 1 < n := by simp [z]; omega
    simp [step,h,z,r]
  have h := total_one z (rimE C.onV) (by simp [rimE,e,h0,h1])
  have up := (C.bounds hn ho).2 (by decide)
  unfold Cycle.chords at *
  rw [splitE] at *
  omega

theorem evenWitness (hn : 5 ≤ n) (ho : n % 2 = 1) :
    ∃ m, m = n+7 ∧ ∃ C : Cycle n m, C.chords = 5 := by
  let r : Fin n := ⟨n-1,by omega⟩
  have hr : 0 < r.val := by dsimp [r]; omega
  let C := tourCycle r hr
  refine ⟨r.val+8,by dsimp [r]; omega,C,?_⟩
  have ha : 12 ≤ tot (armE C.onV) := two_arms r hr
  have hrim (i : Fin n) : C.onV (x i) := inRim r hr i (by dsimp [r]; omega)
  have all : rimE C.onV = fun _ => 1 := by funext i; simp [rimE,hrim]
  have up := (C.bounds hn ho).1
  unfold Cycle.chords at *
  rw [splitE,all,tconst] at *
  have : r.val = n-1 := rfl
  omega


/-- Combined result with no graph-theoretic hypotheses on the family. -/
theorem main (hn : 5 ≤ n) (ho : n % 2 = 1) :
    weight (n:=n) (fun _ => 1) = 4*n+1 ∧
    edgeWeight (n:=n) (fun _ _ => 1) = 7*n ∧
    K4Free n ∧ Proper (@adj n) 4 ∧ ¬ Proper (@adj n) 3 ∧
    (∀ H : V n → V n → Prop, Strict H → Deg2 H ∧ Proper H 3) ∧
    (∀ m, ∀ C : Cycle n m, C.chords ≤ 5 ∧ (m % 2 = 1 → C.chords ≤ 4)) ∧
    (∃ C : Cycle n 9, C.chords = 4) ∧
    (∃ m, m = n+7 ∧ ∃ C : Cycle n m, C.chords = 5) := by
  exact ⟨order n, size n, noK4 hn, four hn, noThree hn ho,
    fun _ h => ⟨degenerate hn h, subThree hn h⟩,
    fun _ C => C.bounds hn ho, oddWitness hn ho, evenWitness hn ho⟩

/-- In particular these examples have unbounded order. -/
theorem unbounded (r : Nat) :
    ∃ n, weight (n:=n) (fun _ => 1) > r ∧ K4Free n ∧
      Proper (@adj n) 4 ∧ ¬Proper (@adj n) 3 ∧
      (∀ H : V n → V n → Prop, Strict H → Proper H 3) ∧
      (∀ m, ∀ C : Cycle n m, C.chords ≤ 5 ∧ (m % 2 = 1 → C.chords ≤ 4)) := by
  let n := 2*r+5
  have hn : 5 ≤ n := by unfold n; omega
  have ho : n % 2 = 1 := by unfold n; omega
  exact ⟨n,by rw [order]; unfold n; omega,noK4 hn,four hn,noThree hn ho,
    fun _ h => subThree hn h,fun _ C => C.bounds hn ho⟩

#print axioms Wheel.main
#print axioms Wheel.unbounded
#print axioms Wheel.edgeDelta
#print axioms Wheel.delta
#print axioms Wheel.asymm
end
end Wheel


namespace Wheel
noncomputable section
open Classical V
variable {n m : Nat}

/-! ## Direct, edge-by-edge interpretation of the chord count -/
theorem edgeSwap (w : V n → V n → Fin m → Nat) :
    edgeWeight (fun p q => tot (w p q)) = tot (fun j => edgeWeight (fun p q => w p q j)) := by
  unfold edgeWeight
  rw [tswap (fun j i => w (x i) (x (step i)) j +
      (w (x i) (y i) j + w (y i) (a i) j + w (y i) (b i) j + w (a i) (b i) j +
       w v (a i) j + w v (b i) j))]
  simp only [tadd]

theorem edgeAdd (f g : V n → V n → Nat) :
    edgeWeight (fun p q => f p q + g p q) = edgeWeight f + edgeWeight g := by
  unfold edgeWeight; rw [←tadd]; congr 1; funext i; dsimp only; omega

namespace Cycle
variable (C : Cycle n m)
def traverses (p q : V n) (i : Fin m) :=
  (p = C.atV i ∧ q = C.atV (step i)) ∨ (p = C.atV (step i) ∧ q = C.atV i)
def direct := edgeWeight (fun p q =>
  bit (C.onV p ∧ C.onV q ∧ ¬∃ j, C.traverses p q j))

theorem once {p q : V n} {i j : Fin m} (h : C.traverses p q i) (k : C.traverses p q j) :
    i = j := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases k with ⟨e,g⟩ | ⟨e,g⟩
  · exact C.inj e
  · have := C.inj g
    exact False.elim (twice_ne C.size i (by rw [this]; exact (C.inj e).symm))
  · have := C.inj e
    exact False.elim (twice_ne C.size i (by rw [this]; exact (C.inj g).symm))
  · exact C.inj g

theorem oneStep (hn : 5 ≤ n) (i : Fin m) :
    edgeWeight (fun p q => bit (C.traverses p q i)) = 1 := by
  have eq (p q : V n) : bit (C.traverses p q i) =
      bit (p = C.atV i ∧ q = C.atV (step i)) + bit (p = C.atV (step i) ∧ q = C.atV i) := by
    have ne : C.atV (step i) ≠ C.atV i := fun e => step_ne C.size i (C.inj e)
    unfold traverses bit; split <;> split <;> split <;> grind
  simp only [eq]
  rw [edgeAdd,edgeDelta,edgeDelta]
  rcases C.walk i with h|h
  · rw [bt h,bf (asymm hn _ _ h)]
  · rw [bt h,bf (asymm hn _ _ h)]

theorem direct_eq (hn : 5 ≤ n) : C.direct = C.chords := by
  have each (p q : V n) :
      bit (C.onV p ∧ C.onV q) =
      bit (C.onV p ∧ C.onV q ∧ ¬∃ j, C.traverses p q j) +
      tot (fun j => bit (C.traverses p q j)) := by
    by_cases hit : ∃ i, C.traverses p q i
    · obtain ⟨i,hi⟩ := hit
      have a : C.onV p ∧ C.onV q := by
        rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
        · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
      have eq (j : Fin m) : C.traverses p q j = (j = i) :=
        propext ⟨fun e => C.once e hi,by rintro rfl; exact hi⟩
      rw [bt a, bf (fun h => h.2.2 ⟨i,hi⟩)]
      simp only [eq,tone,Nat.zero_add]
    · have h (j : Fin m) : ¬ C.traverses p q j := fun e => hit ⟨j,e⟩
      simp [h,tconst]
  have eq : induced C.onV = C.direct + m := by
    unfold induced
    simp only [each]
    rw [edgeAdd,edgeSwap (fun p q j => bit (C.traverses p q j))]
    simp only [C.oneStep hn,tconst,Nat.mul_one,direct]
  unfold chords; omega

theorem direct_bounds (hn : 5 ≤ n) (ho : n % 2 = 1) :
    C.direct ≤ 5 ∧ (m % 2 = 1 → C.direct ≤ 4) := by
  rw [C.direct_eq hn]; exact C.bounds hn ho
end Cycle
#print axioms Wheel.Cycle.direct_eq
#print axioms Wheel.Cycle.direct_bounds
end
end Wheel
