import threading
import time

def _open_first_link():
    try:
        from duckduckgo_search import DDGS
        print("Imported DDGS")
        results = DDGS().text("instagram", max_results=1)
        print("Results:", results)
    except Exception as e:
        print(f"[Nova] Failed to open first link: {e}")

threading.Thread(target=_open_first_link, daemon=True).start()
time.sleep(2)
