/* What the music's C asks of SDL: a wait for its own clock.  music.rs has it. */
#ifndef DOOM_SDL_H
#define DOOM_SDL_H

typedef struct SDL_mutex SDL_mutex;
typedef struct SDL_cond SDL_cond;

SDL_mutex *SDL_CreateMutex(void);
SDL_cond *SDL_CreateCond(void);
void SDL_DestroyMutex(SDL_mutex *mutex);
void SDL_DestroyCond(SDL_cond *cond);
int SDL_LockMutex(SDL_mutex *mutex);
int SDL_UnlockMutex(SDL_mutex *mutex);
int SDL_CondSignal(SDL_cond *cond);
int SDL_CondWait(SDL_cond *cond, SDL_mutex *mutex);

#endif
